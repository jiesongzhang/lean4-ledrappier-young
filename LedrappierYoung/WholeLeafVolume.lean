import LedrappierYoung.LeafSectionsVolume

/-!
# A measurable family of Hausdorff measures on strong leaves

The measurable version comes from closed tail sections and does not
require any measurable choice of parametrizations.
-/

noncomputable section

open MeasureTheory Filter Set Metric Manifold ProbabilityTheory SmoothDynamics.FastLeaves
open scoped Topology ENNReal NNReal

namespace LedrappierYoung

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))

variable {d k : ℕ} {X : Type} [MetricSpace X] [ChartedSpace V(d) X] [IsManifold I(d) 1 X]
    {W : ∀ x : X, Submodule ℝ (TangentSpace I(d) x)}
    {T : X ≃ X} {lam : Fin k → ℝ} {i : Fin k} {x : X} {v : ℝ}

theorem LeafGeometry.tail_eq (G : LeafGeometry T lam i W x) (hv : InGap lam i v) :
    Prod.mk x ⁻¹' (⋃ N, tailSection T v N) = strongLeaf T (lam i) x := by
  ext y
  constructor
  · intro h
    obtain ⟨N, hN⟩ := mem_iUnion.mp h
    obtain ⟨s, hs, hsv⟩ := hv.lower
    rw [← G.gap s hs]
    refine mem_iff_exp_bound.mpr ⟨v, hsv, 1, zero_le_one, ?_⟩
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [one_mul, mul_comm (-v)]
    exact hN n hn
  · intro h
    have htail : ∀ᶠ n : ℕ in atTop, dist (T.symm^[n] x) (T.symm^[n] y) < scale (-v) n := by
      apply eventually_dist_lt (h v hv.1 hv.2.1) (R := scale (-v)) zero_lt_one
      exact Eventually.of_forall fun n => by
        rw [one_mul]
        exact (congrArg Real.exp (mul_comm (-v) (n : ℝ))).le
    obtain ⟨N, hN⟩ := eventually_atTop.mp htail
    exact mem_iUnion.mpr ⟨N, fun n hn => (hN n hn).le⟩

variable [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {m : ℕ} {K : ℝ≥0}

omit [MetricSpace X] [BorelSpace X] [CompactSpace X] in
private theorem sigmaFinite_restrict_sections {ν : Measure X} {A : ℕ → Set X}
    (ha : ∀ j, MeasurableSet (A j)) (hf : ∀ j, ν (A j) ≠ ∞) :
    SigmaFinite (ν.restrict (⋃ j, A j)) := by
  refine ⟨⟨⟨fun j => A j ∪ (⋃ j, A j)ᶜ, fun _ => mem_univ _, ?_, ?_⟩⟩⟩
  · intro j
    rw [Measure.restrict_apply ((ha j).union (MeasurableSet.iUnion ha).compl)]
    exact lt_of_le_of_lt (measure_mono (fun _ hx =>
      hx.1.resolve_right (fun h => h hx.2))) (lt_top_iff_ne_top.mpr (hf j))
  · ext x
    simp only [mem_iUnion, mem_union, mem_compl_iff, mem_univ, iff_true]
    by_cases h : ∃ i, x ∈ A i
    · obtain ⟨i, hi⟩ := h
      exact ⟨i, Or.inl hi⟩
    · exact ⟨0, Or.inr h⟩

/-- The Hausdorff dimension here is that of the entire geometric leaf.
The dimension of a conditional probability on it can be smaller. -/
theorem exists_strong_volume (ht : MeasurePreserving T.symm μ μ) (hi : Continuous T.symm)
    (hT : LipschitzWith K T) (hv : InGap lam i v) (hm : 0 < m)
    (hg : ∀ᵐ x ∂μ, LeafGeometry T lam i W x ∧ Module.finrank ℝ (W x) = m) :
    ∃ κ : Kernel X X, IsSFiniteKernel κ ∧ ∀ᵐ x ∂μ,
      κ x = (μH[(m : ℝ)] : Measure X).restrict (strongLeaf T (lam i) x) ∧
      SigmaFinite (κ x) ∧ 0 < κ x univ ∧ dimH (strongLeaf T (lam i) x) = m := by
  have hd : ∀ᵐ x ∂μ, ∃ t, InGap lam i t ∧ ∃ j : V(m) → X,
      SmoothPlaque T W x t j ∧ CapturesAt T x v j := by
    filter_upwards [hg] with x hx
    rw [← hx.2]
    obtain ⟨t, ht', _, h⟩ := hx.1.disk v hv
    exact ⟨t, ht', h⟩
  have hfin := finite_tail_sections ht hi hT hv.1 hm (hd.mono fun _ hx => by
    obtain ⟨_, _, _, hj, hc⟩ := hx
    exact hj.hausdorff_tube_ne_top hc)
  obtain ⟨κ, hκ, hk⟩ := exists_hausdorff_kernel (isClosed_tailSection hi v) hm hfin
  refine ⟨κ, hκ, ?_⟩
  filter_upwards [hg, hk, hfin, hd] with x hx he hf h
  obtain ⟨t, ht', j, hj, _⟩ := h
  have hsub : j '' ball 0 1 ⊆ strongLeaf T (lam i) x := by
    rintro _ ⟨u, hu, rfl⟩
    exact hx.1.mem ht' hj (by simpa using (mem_ball.mp hu).le)
  have hp : 0 < μH[(m : ℝ)] (strongLeaf T (lam i) x) :=
    (hj.hausdorff_ball_pos zero_lt_one le_rfl).trans_le (measure_mono hsub)
  rw [hx.1.tail_eq hv] at he
  refine ⟨he, ?_, ?_, ?_⟩
  · rw [he, ← hx.1.tail_eq hv, preimage_iUnion]
    exact sigmaFinite_restrict_sections
      (fun n => ((isClosed_tailSection hi v n).preimage
        (continuous_const.prodMk continuous_id)).measurableSet) hf
  · rwa [he, Measure.restrict_apply_univ]
  · rw [← ENNReal.coe_natCast]
    apply le_antisymm
    · rw [← hx.1.tail_eq hv, preimage_iUnion, dimH_iUnion]
      refine iSup_le fun n => dimH_le_of_hausdorffMeasure_ne_top ?_
      rw [NNReal.coe_natCast]
      exact hf n
    · apply le_dimH_of_hausdorffMeasure_ne_zero
      rw [NNReal.coe_natCast]
      exact hp.ne'

end LedrappierYoung
