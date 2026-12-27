import LedrappierYoung.SpectralWindows
import LedrappierYoung.SpectralCuts
import LedrappierYoung.MarkerGrid
import LedrappierYoung.MarkerDecay
import LedrappierYoung.RecurrentCode

/-!
# Backward contraction inside the final fast leaf

A neutral direction may keep an entire observed past from contracting.
For two points on the same fast leaf, the weighted chord is bounded
because it tends to zero. The finite window comparisons turn this
pairwise boundedness into a uniform bound on a set of positive measure.
-/

open MeasureTheory Set Filter Metric ErgodicTheory
open SmoothDynamics.FastLeaves SmoothDynamics.Subordinate
open scoped Matrix.Norms.L2Operator NNReal Topology

namespace LedrappierYoung

open Recurrent

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [CompactSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]

section Observation

variable {T : X ≃ X} {K : Set X} {r t a b ω : ℝ} {N m : ℕ}
    {π : X → Fin m → ℝ} {L L' P J : ℝ≥0}

/-- A single observation with prescribed clearance and a block estimate
for every rate below `ω+a` on pairs with common past in the fast leaf. -/
theorem WeightedTubeWindows.observation (H : WeightedTubeWindows T K r t a ω N)
    (hi : Ergodic T.symm μ) (hT : LipschitzWith L T) (hi' : LipschitzWith L' T.symm)
    (hπ : LipschitzWith P π) (hj : AntilipschitzWith J π) (hK : IsCompact K)
    (hμ : 0 < μ K) (hr : 0 < r) (ht : 0 < t) (ha : 0 < a) (hω : 0 < ω) (hb : t < b) :
    ∃ w : X → ℕ × (Fin m → ℤ), Measurable w ∧ BoundedBranches T w ∧
      ClearPast μ T w univ b ∧ Blocks μ T w univ ω (ω+a) := by
  obtain ⟨G, hm, hg, htube, hclear⟩ :=
    marker_tube hi.toMeasurePreserving hi'.continuous hK hμ (half_pos hr) ht hb
  obtain ⟨ε, D, he, hd, hε, hbudget⟩ := marker_budget hr ht N L'
  obtain ⟨w, hw, hbr, hcl, hmesh⟩ :=
    marker_grid hi hT hπ hj hm hg (ht.trans hb) hclear he hd
  refine ⟨w, hw, hbr, hcl, ?_⟩
  have hall := ae_all_iff.mpr fun m : ℕ =>
    (hi.toMeasurePreserving.iterate m).quasiMeasurePreserving.ae hmesh
  obtain ⟨U, hU, hUm, hU₀⟩ := exists_measurable_superset_of_null (ae_iff.mp hall)
  have hg' : 0 < μ (G ∩ Uᶜ) := by
    rwa [measure_inter_conull (by rwa [compl_compl])]
  let C := scale ω (N+1) * max 1 (diam (univ : Set X))
  have hc : 0 < C := mul_pos (scale_pos _ _) (zero_lt_one.trans_le (le_max_left _ _))
  intro s _ hs
  refine ⟨G ∩ Uᶜ, C * scale a (N+1), hm.inter hUm.compl, hg',
    mul_pos hc (scale_pos _ _), ?_⟩
  intro x hx _ y _ hp hy n
  let d (i : ℕ) := scale ω i * dist (T.symm^[i] x) (T.symm^[i] y)
  have hbd : BddAbove (range d) := by
    have hlim : Tendsto d atTop (𝓝 0) := by
      simpa only [d, scale, mul_comm ω] using weighted_dist_tendsto_zero hy
    exact hlim.bddAbove_range
  have hinit (i : ℕ) (hi : i < N+1) : d i ≤ C := by
    exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hi.le) hω.le))
      ((dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)).trans
        (le_max_right _ _)) dist_nonneg (scale_pos _ _).le
  have hh := not_not.mp (mt (@hU x) hx.2)
  have hbound := variable_window_decay_bdd_endpoints ha hc hbd hinit
    (weighted_marker_window hr hi' H htube hε hbudget hx.1
      (y := y) (fun m n hn => hh m n hn _ (congrFun hp m))) n
  apply le_of_mul_le_mul_left _ (scale_pos ω n)
  refine hbound.trans ?_
  rw [mul_left_comm (scale ω n)]
  apply mul_le_mul_of_nonneg_left _ (mul_pos hc (scale_pos _ _)).le
  rw [scale, scale, scale, ← Real.exp_add, Real.exp_le_exp, ← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith only [hs]) (Nat.cast_nonneg _)

end Observation

namespace RegularSplitting

variable {d k : ℕ} {T : X ≃ᵐ X} {A : X → Matrix (Fin d) (Fin d) ℝ}
    {U : Set X} {lam : Fin k → ℝ} {rank : Finset (Fin k) → ℕ}
    {E : Fin k → X → Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    {D : X → Set X} {p : X → X → EuclideanSpace ℝ (Fin d)}
    {f : X → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {B K M α u : ℝ} {q : ℕ} {τ χ t : ℕ → ℝ} {idx : ℕ → Fin k}
    {L N J K' : ℝ≥0} {m : ℕ} {π : X → Fin m → ℝ}

local notation "mat" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)

/-- At a positive last cutoff use the smallest positive exponent as the
middle band and half the cutoff as the upper bound for the slow band. -/
theorem clear_neutral_observation (R : RegularSplitting μ T A U k lam E rank)
    (ht : Ergodic T μ)
    (hk : 1 ≤ K) (hK : ∀ x ∈ U, ‖A x‖ ≤ K ∧ ‖(A x)⁻¹‖ ≤ K)
    (P : AmbientCharts T.toEquiv U D p f B)
    (F : AmbientDerivative U f (fun x => mat (backwardGen A T x)) M α)
    (hu : 0 < u) (hs : u ≤ 1) (hball : ∀ x ∈ U, closedBall x u ⊆ D x)
    (hT : LipschitzWith L T) (hback : LipschitzWith N T.symm)
    (hπ : LipschitzWith K' π) (hj : AntilipschitzWith J π)
    (H : PositiveCuts lam q τ χ t idx (Real.log (max 1 (L:ℝ))))
    (htau : 0 < τ q) {β : ℝ} (hβ : 0 < β) :
    ∃ (w : X → ℕ × (Fin m → ℤ)) (s : ℝ), τ q < s ∧ Measurable w ∧
      BoundedBranches T.toEquiv w ∧ ClearPast μ T.toEquiv w univ β ∧
      Blocks μ T.toEquiv w univ (τ q) s := by
  obtain ⟨i, hi⟩ : ∃ i, i + 1 = q := ⟨q - 1, by have := H.count; omega⟩
  have hi' : i < q := by omega
  have hχ := (max_lt_iff.mp (H.gap i hi')).2
  have hgap := (H.above i hi').trans (H.margin i hi')
  rw [H.rates i hi', hi] at hχ
  rw [H.rates i hi'] at hgap
  have hslow (j : Fin k) (hj : j > idx i) : lam j < τ q / 2 := by
    refine lt_of_le_of_lt (le_of_not_gt fun h => ?_) (half_pos htau)
    have hjq := (H.positives j).mp h
    have hidx := H.indices i hi'
    have hij := Fin.lt_def.mp hj
    omega
  obtain ⟨Z, r, a, n, hZ, hm, hr, ha, hw⟩ :=
    R.weighted_tube_windows ht hk hK P F hu hs hball (idx i) htau.le hχ
      (H.faster i hi') hslow hgap (half_lt_self htau) (half_pos hβ)
  obtain ⟨w, hw', hbr, hc, hd⟩ := hw.observation (Ergodic.symm (e := T) ht) hT hback
    hπ hj hZ hm hr (half_pos hβ) ha htau (half_lt_self hβ)
  exact ⟨w, τ q + a, lt_add_of_pos_right _ ha, hw', hbr, hc, hd⟩

end RegularSplitting
end LedrappierYoung
