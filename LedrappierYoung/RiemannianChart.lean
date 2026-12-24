/-
Copyright (c) 2025 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SmoothDynamics.RiemannianVolume

/-!
# Local metric control of preferred charts

The inverse estimate adapts the segment argument of
`eventually_riemannianEDist_le_edist_extChartAt` in
Mathlib/Geometry/Manifold/Riemannian/Basic.lean to two varying endpoints.
The direct estimate uses the pairwise version in SmoothDynamics.
-/

open Bundle Manifold Filter Metric MeasureTheory Set
open scoped NNReal ENNReal Topology ContDiff

namespace LedrappierYoung

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I 1 M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
attribute [local instance] normedSpaceTangentSpaceVectorSpace

set_option backward.isDefEq.respectTransparency false in
/-- A single chart and a single bound work for all pairs in a neighbourhood. -/
theorem local_inverse_chart_estimate (x : M) :
    ∃ S ∈ 𝓝 x, S ⊆ (chartAt H x).source ∧ ∃ C : ℝ≥0, 0 < C ∧ ∀ a ∈ S, ∀ b ∈ S,
      dist a b ≤ C * dist (extChartAt I x a) (extChartAt I x b) := by
  obtain ⟨C, hC, hbound⟩ := eventually_eNorm_mfderivWithin_symm_extChartAt_lt I x
  obtain ⟨r, hr, hball⟩ : ∃ r > 0,
      ball (extChartAt I x x) r ∩ range I ⊆ (extChartAt I x).target ∩
        {y | ‖mfderiv[range I] (extChartAt I x).symm y‖ₑ < C} :=
    mem_nhdsWithin_iff.1 (inter_mem (extChartAt_target_mem_nhdsWithin x) hbound)
  have hV : (extChartAt I x) ⁻¹' (ball (extChartAt I x x) r ∩ range I) ∈ 𝓝 x := by
    apply extChartAt_preimage_mem_nhds_of_mem_nhdsWithin (by simp)
    rw [inter_comm]
    exact inter_mem_nhdsWithin _ (ball_mem_nhds _ hr)
  refine ⟨_, inter_mem hV (chart_source_mem_nhds H x), inter_subset_right, C, hC, ?_⟩
  rintro a ⟨ha, has⟩ b ⟨hb, hbs⟩
  suffices edist a b ≤ C * edist (extChartAt I x a) (extChartAt I x b) by
    simpa [ENNReal.toReal_mul, ← dist_edist] using ENNReal.toReal_mono (by finiteness) this
  rw [IsRiemannianManifold.out (I := I)]
  let η := ContinuousAffineMap.lineMap (R := ℝ) (extChartAt I x a) (extChartAt I x b)
  let γ := (extChartAt I x).symm ∘ η
  have hη : Icc 0 1 ⊆ ⇑η ⁻¹' ((extChartAt I x).target ∩
        {y | ‖mfderiv[range I] (extChartAt I x).symm y‖ₑ < C}) := by
    simp only [← image_subset_iff, ContinuousAffineMap.coe_lineMap_eq,
      ← segment_eq_image_lineMap, η]
    exact (((convex_ball _ _).inter I.convex_range).segment_subset ha hb).trans hball
  simp only [preimage_inter, subset_inter_iff] at hη
  have η_smooth : CMDiff[Icc 0 1] 1 η := by
    rw [contMDiffOn_iff_contDiffOn]
    exact η.contDiff.contDiffOn
  have : riemannianEDist I a b ≤ pathELength I γ 0 1 := by
    apply riemannianEDist_le_pathELength _ _ _ zero_le_one
    · exact (contMDiffOn_extChartAt_symm x).comp η_smooth hη.1
    · simp [γ, η, ContinuousAffineMap.coe_lineMap_eq, has]
    · simp [γ, η, ContinuousAffineMap.coe_lineMap_eq, hbs]
  apply this.trans
  rw [← lintegral_fderiv_lineMap_eq_edist, pathELength_eq_lintegral_mfderivWithin_Icc,
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  apply setLIntegral_mono' measurableSet_Icc (fun t ht ↦ ?_)
  have : mfderiv[Icc 0 1] γ t =
      (mfderiv[range I] (extChartAt I x).symm (η t)) ∘L (mfderiv[Icc 0 1] η t) := by
    apply mfderivWithin_comp
    · exact mdifferentiableWithinAt_extChartAt_symm (hη.1 ht)
    · exact η_smooth.mdifferentiableOn one_ne_zero t ht
    · exact hη.1.trans (preimage_mono (extChartAt_target_subset_range x))
    · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
      exact uniqueDiffOn_Icc zero_lt_one t ht
  have : mfderiv[Icc 0 1] γ t 1 =
      (mfderiv[range I] (extChartAt I x).symm (η t)) (mfderiv[Icc 0 1] η t 1) := congr($this 1)
  rw [this]
  apply (ContinuousLinearMap.le_opENorm _ _).trans
  gcongr
  · exact (hη.2 ht).le
  · simp only [mfderivWithin_eq_fderivWithin]
    exact le_of_eq rfl

end

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))

/-- In a preferred Euclidean chart, Riemannian and coordinate distances
are bi-Lipschitz equivalent on a neighbourhood of its centre. -/
theorem riemannian_chart {d : ℕ} {X : Type} [MetricSpace X] [ChartedSpace E(d) X]
    [IsManifold I(d) 1 X] [RiemannianBundle (fun x : X ↦ TangentSpace I(d) x)]
    [IsContinuousRiemannianBundle E(d) (fun x : X ↦ TangentSpace I(d) x)]
    [IsRiemannianManifold I(d) X] (x : X) :
    ∃ S ∈ 𝓝 x, S ⊆ (chartAt E(d) x).source ∧ ∃ C : ℝ, 0 < C ∧ ∀ a ∈ S, ∀ b ∈ S,
      dist (chartAt E(d) x a) (chartAt E(d) x b) ≤ C * dist a b ∧
      dist a b ≤ C * dist (chartAt E(d) x a) (chartAt E(d) x b) := by
  obtain ⟨V, hV, hs, C, hC, h⟩ := local_inverse_chart_estimate I(d) x
  obtain ⟨U, D, hx, ho, hl⟩ :=
    SmoothDynamics.RiemannianVolume.local_lipschitz_extChartAt I(d) x
  refine ⟨_, inter_mem hV (ho.mem_nhds hx), inter_subset_left.trans hs,
    max (C : ℝ) D, lt_max_of_lt_left (by exact_mod_cast hC), ?_⟩
  rintro a ⟨ha, hu⟩ b ⟨hb, hv⟩
  exact ⟨(hl.dist_le_mul a hu b hv).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      dist_nonneg),
    (h a ha b hb).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)⟩

end LedrappierYoung
