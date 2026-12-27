import LedrappierYoung.NeutralGrid
import LedrappierYoung.SpectralPast

/-!
# Auxiliary neutral observations from an ambient derivative

For a specified neutral band, take a bounded-branching grid fitting
its Lyapunov radius. Choose a single measurable representative for
each grid past. Compactness puts the entire past inside every negative
slow cutoff. The zero block supplies a coordinate and a fast error
rate independent of the width of the neutral band.
-/

open MeasureTheory Set Filter ErgodicTheory Metric
open SmoothDynamics.Subordinate SmoothDynamics.FastLeaves
open scoped Matrix.Norms.L2Operator NNReal

namespace LedrappierYoung.RegularSplitting

open Recurrent

variable {X : Type} [MeasurableSpace X] [MetricSpace X] [CompactSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {d k : ℕ} {T : X ≃ᵐ X} {A : X → Matrix (Fin d) (Fin d) ℝ}
    {U : Set X} {lam : Fin k → ℝ} {rank : Finset (Fin k) → ℕ}
    {E : Fin k → X → Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    {D : X → Set X} {p : X → X → EuclideanSpace ℝ (Fin d)}
    {f : X → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {B K M α u ζ : ℝ} {L J K' : ℝ≥0} {m : ℕ} {π : X → Fin m → ℝ}

local notation "mat" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)

/-- For one tolerance no uniform lower bound on the chart radius is needed. -/
theorem LocalEstimates.on_grid {i : Fin k} {a b g v : ℝ}
    (H : LocalEstimates μ T U rank i B u v a b g ζ) (hv : v < 0) (hs : u ≤ 1)
    (hT : LipschitzWith L T) (hπ : LipschitzWith K' π) (hj : AntilipschitzWith J π) :
    ∃ (w : X → ℕ × (Fin m → ℤ)) (V : Set X), Measurable w ∧ BoundedBranches T.toEquiv w ∧
      MeasurableSet V ∧ (∀ᵐ x ∂μ, x ∈ V) ∧
      ControlAt T.toEquiv V (fun x y => past T.toEquiv w x = past T.toEquiv w y)
        (rank {i}) a b g := by
  obtain ⟨Y, ρ, _, _, hY, hf, _, hm, hp, hρ, hlog, _, _, hc⟩ := H
  obtain ⟨w, hw, hbr, hsmall⟩ := radius_grid (T := T.toEquiv) hT hπ hj hm hp
    (fun x => (hρ x).trans hs) hlog
  have hi : Measurable T.toEquiv.symm := T.symm.measurable
  obtain ⟨z, hz, he, hzgood⟩ := past_representative hi hw hY hf
  let V := {x | z x ∈ Y ∧ past T.toEquiv w (z x) = past T.toEquiv w x}
  have hw' := measurable_past hi hw
  have hV : MeasurableSet V :=
    (hz hY).inter (measurableSet_eq_fun (hw'.comp hz) hw')
  have hgood (x : X) (hx : x ∈ V) : z x ∈ Y ∧ past T.toEquiv w (z x) = past T.toEquiv w x := hx
  have ht (x : X) (hx : x ∈ V) : Tracks T.toEquiv ρ (z x) x :=
    tracks_of_past hsmall (hgood x hx).2
  have hleaf (x y : X) : y ∈ leaf T.toEquiv v x := by
    refine mem_iff_exp_bound.mpr ⟨0, hv, diam (univ : Set X), diam_nonneg,
      .of_forall fun n => ?_⟩
    rw [neg_zero, zero_mul, Real.exp_zero, mul_one]
    exact dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)
  refine ⟨w, V, hw, hbr, hV, hzgood, ?_⟩
  exact finite_coordinate finrank_euclideanSpace_fin
    (hc V z (fun x y => past T.toEquiv w x = past T.toEquiv w y) hV hz
      (fun x hx => (hgood x hx).1) ht (fun x _ y _ h => he x y h) (fun x _ y _ _ => hleaf x y))

variable (R : RegularSplitting μ T A U k lam E rank)

include R in
/-- Choose the neutral frame at the zero exponent. The terminal cutoff
can be anywhere below the least positive exponent. -/
theorem neutral_grids (ht : Ergodic T μ)
    (hk : 1 ≤ K) (hK : ∀ x ∈ U, ‖A x‖ ≤ K ∧ ‖(A x)⁻¹‖ ≤ K)
    (P : AmbientCharts T.toEquiv U D p f B)
    (F : AmbientDerivative U f (fun x => mat (backwardGen A T x)) M α)
    (hu : 0 < u) (hs : u ≤ 1) (hball : ∀ x ∈ U, closedBall x u ⊆ D x)
    (hT : LipschitzWith L T) (hπ : LipschitzWith K' π) (hj : AntilipschitzWith J π)
    (i : Fin k) (hzero : lam i = 0) {t : ℝ} (hfast : ∀ j < i, t < lam j) :
    NeutralGrids μ T.toEquiv t (rank {i}) := by
  have hpos (j) (hj : j < i) : max 0 t < lam j :=
    max_lt (hzero.ge.trans_lt (R.strict hj)) (hfast j hj)
  obtain ⟨c, σ, g, _, hg, hcs, htg⟩ := faster_interval hpos
  have hfast' (j) (hj : j < i) : g < lam j := by
    linarith only [hcs, (hg j (Finset.mem_Iio.mpr hj)).1]
  obtain ⟨b, ξ, v, _, hv, hbx, hv₀⟩ :=
    slower_interval (i := i) (τ := 0) (fun j hj => (R.strict hj).trans_eq hzero)
  have hslow (j) (hj : i < j) : lam j < v := by
    linarith only [hbx, (hv j (Finset.mem_Ioi.mpr hj)).2]
  refine ⟨g, htg, fun ε hε hε' => ?_⟩
  obtain ⟨a, ha, ha'⟩ := exists_between (max_lt hv₀ (neg_lt_zero.mpr hε))
  have h := R.local_estimates ht hk hK P F hu hs hball i hzero.ge hfast' hslow
    (max_lt_iff.mp ha).1 (ha'.trans_eq hzero.symm) (hzero.trans_lt hε) hε' zero_lt_one
  obtain ⟨w, V, hw, hbr, hV, hfull, hctrl⟩ := h.on_grid hv₀ hs hT hπ hj
  exact ⟨m, w, V, hw, hbr, hV, hfull, hctrl.relax (max_lt_iff.mp ha).2.le le_rfl⟩

end LedrappierYoung.RegularSplitting
