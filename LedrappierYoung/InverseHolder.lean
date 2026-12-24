import LedrappierYoung.PairDerivative

/-!
# Inverting the coordinate Hölder estimate

The two inverse chart representatives are C¹. On a small neighborhood the
inverse representative is Lipschitz and its derivative is bounded. The
change of its derivative is the change of the forward derivative between
the two preimages, composed on each side with an inverse derivative.
-/

open Manifold Metric Set Filter
open scoped Topology NNReal

namespace LedrappierYoung

section

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem inverse_change {A B C D : V →L[ℝ] V}
    (h : A.comp C = ContinuousLinearMap.id ℝ V)
    (h' : D.comp B = ContinuousLinearMap.id ℝ V) :
    ‖A - B‖ ≤ ‖A‖ * (‖D - C‖ * ‖B‖) := by
  have he : A.comp ((D - C).comp B) = A - B := by
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
      ← ContinuousLinearMap.comp_assoc A C B, h, h',
      ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]
  rw [← he]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))

private theorem inverse_derivatives (e : OpenPartialHomeomorph V V) (x : V)
    (hx : x ∈ e.source) (h : DifferentiableAt ℝ e x)
    (h' : DifferentiableAt ℝ e.symm (e x)) :
    (fderiv ℝ e.symm (e x)).comp (fderiv ℝ e x) = ContinuousLinearMap.id ℝ V ∧
      (fderiv ℝ e x).comp (fderiv ℝ e.symm (e x)) = ContinuousLinearMap.id ℝ V := by
  constructor
  · exact (h'.hasFDerivAt.comp _ h.hasFDerivAt).unique
      ((hasFDerivAt_id _).congr_of_eventuallyEq
        (eventuallyEq_of_mem (e.open_source.mem_nhds hx) (fun _ => e.left_inv)))
  · have hh : DifferentiableAt ℝ e (e.symm (e x)) := by rwa [e.left_inv hx]
    have he := (hh.hasFDerivAt.comp _ h'.hasFDerivAt).unique
      ((hasFDerivAt_id _).congr_of_eventuallyEq
        (eventuallyEq_of_mem (e.open_target.mem_nhds (e.map_source hx)) (fun _ => e.right_inv)))
    rwa [e.left_inv hx] at he

/-- Inversion preserves the exponent of a locally Hölder derivative. -/
theorem HolderDerivativeAt.inverse {α : ℝ} (hα : 0 < α) (e : OpenPartialHomeomorph V V)
    {x : V} (hx : x ∈ e.source) (h : ContDiffAt ℝ 1 e x)
    (hg : HolderDerivativeAt e.symm α (e x)) : HolderDerivativeAt e α x := by
  obtain ⟨C, hC, s, hs, hd, hg⟩ := hg
  obtain ⟨L, t, ht, hl⟩ := h.exists_lipschitzOnWith
  let K := ‖fderiv ℝ e x‖ + 1
  have hK : 0 < K := by unfold K; positivity
  let B := (L : ℝ) + 1
  have hB : 0 < B := by unfold B; positivity
  let u := {y | y ∈ e.source ∧ DifferentiableAt ℝ e y ∧ e y ∈ s ∧
    y ∈ t ∧ ‖fderiv ℝ e y‖ ≤ K}
  have hu : u ∈ 𝓝 x := by
    have hn : ∀ᶠ y in 𝓝 x, ‖fderiv ℝ e y‖ < K :=
      (h.continuousAt_fderiv one_ne_zero).norm.eventually
        (gt_mem_nhds (by simp [K]))
    filter_upwards [e.open_source.mem_nhds hx, h.eventually (by norm_num),
      h.continuousAt.preimage_mem_nhds hs, ht, hn] with y hy hy' hy'' hty hky
    exact ⟨hy, hy'.differentiableAt one_ne_zero, hy'', hty, hky.le⟩
  refine ⟨K * (C * B ^ α * K), by positivity, u, hu, fun _ hy => hy.2.1, ?_⟩
  rintro y ⟨hy, hdy, hsy, hty, hky⟩ z ⟨hz, hdz, hsz, htz, hkz⟩
  have hl' : dist (e z) (e y) ≤ B * dist z y := (hl.dist_le_mul _ htz _ hty).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg)
  have hb := (hg _ hsz _ hsy).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hl' hα.le) hC.le)
  rw [Real.mul_rpow hB.le dist_nonneg, dist_comm z y] at hb
  refine (inverse_change (inverse_derivatives e y hy hdy (hd _ hsy)).2
    (inverse_derivatives e z hz hdz (hd _ hsz)).1).trans ?_
  refine (mul_le_mul hky (mul_le_mul hb hkz (norm_nonneg _) ((norm_nonneg _).trans hb))
    (by positivity) hK.le).trans ?_
  exact le_of_eq (by ring)

end

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))

variable {d : ℕ} {X : Type} [MetricSpace X] [ChartedSpace E(d) X]
    [IsManifold I(d) 1 X] [MeasurableSpace X] {T : X ≃ᵐ X} {α : ℝ}

/-- For a C¹ diffeomorphism, the coordinate Hölder assumption on the
forward derivative also controls the derivative in inverse charts. -/
theorem ChartHolder.inverse (hh : ChartHolder d T α) (hT : ContMDiff I(d) I(d) 1 T)
    (hi : ContMDiff I(d) I(d) 1 T.symm) : ChartHolder d T.symm α := by
  refine ⟨hh.pos, fun i j x hx hy => ?_⟩
  let F : X ≃ₜ X := ⟨T.symm.toEquiv, hi.continuous, hT.continuous⟩
  let c := chartAt E(d) i
  let b := chartAt E(d) j
  let e := c.symm.trans (F.toOpenPartialHomeomorph.trans b)
  have hx' : T (T.symm x) ∈ c.source := by rwa [T.apply_symm_apply]
  have hs : c x ∈ e.source := by
    refine ⟨c.map_source hx, ?_⟩
    change c.symm (c x) ∈ (F.toOpenPartialHomeomorph.trans b).source
    rw [c.left_inv hx]
    exact ⟨mem_univ _, hy⟩
  have h₁ : ContMDiffAt I(d) I(d) 1 c.symm (c x) :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds (c.map_source hx))
  have h₂ : ContMDiffAt I(d) I(d) 1 b ((T.symm ∘ c.symm) (c x)) := by
    rw [Function.comp_apply, c.left_inv hx]
    exact contMDiffOn_chart.contMDiffAt (b.open_source.mem_nhds hy)
  have h : ContDiffAt ℝ 1 e (c x) := (h₂.comp _ ((hi _).comp _ h₁)).contDiffAt
  have he : e (c x) = b (T.symm x) := by
    change b (T.symm (c.symm (c x))) = _
    rw [c.left_inv hx]
  refine HolderDerivativeAt.inverse hh.pos e hs h ?_
  rw [he]
  exact hh.local_estimate j i _ hy hx'

end LedrappierYoung
