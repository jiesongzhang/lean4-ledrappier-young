import LedrappierYoung.AmbientFormula
import LedrappierYoung.NeutralBands
import LedrappierYoung.NeutralCoding
import LedrappierYoung.NeutralPositive

/-!
# The observed flag for an arbitrary spectrum with a positive exponent

One neutral grid fixes the labels. Additional grids enter only the proof
of the terminal entropy equality. The same regular splitting determines
the exponents, cutoffs, and dimensions in the conclusion.
-/

open MeasureTheory Set Filter ErgodicTheory Metric
open InvariantGraphs InvariantGraphs.LedrappierYoung ErgodicTheory.Entropy
open scoped Matrix.Norms.L2Operator NNReal

namespace LedrappierYoung

open Recurrent SmoothDynamics.Subordinate

variable {X : Type} [MeasurableSpace X] [MetricSpace X] {μ : Measure X}
    {d k : ℕ} {T : X ≃ᵐ X} {A : X → Matrix (Fin d) (Fin d) ℝ}
    {U : Set X} {lam : Fin k → ℝ} {rank : Finset (Fin k) → ℕ}
    {E : Fin k → X → Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    {D : X → Set X} {p : X → X → EuclideanSpace ℝ (Fin d)}
    {f : X → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {B K M α u ζ : ℝ} {q : ℕ} {τ χ t : ℕ → ℝ} {idx : ℕ → Fin k}

local notation "mat" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)

variable [IsProbabilityMeasure μ] [CompactSpace X] [BorelSpace X]

/-- The flag is built from one countable past. This assertion does not
require the whole past fibre to contract at a positive rate. -/
def ObservedFlag (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ X)
    (U : Set X) (lam : Fin k → ℝ) (rank : Finset (Fin k) → ℕ) : Prop :=
  ∃ (q : ℕ) (τ χ t : ℕ → ℝ) (idx : ℕ → Fin k) (ℓ : ℝ), PositiveCuts lam q τ χ t idx ℓ ∧
    ∃ (m : ℕ) (w : X → ℕ × (Fin m → ℤ)) (V W : Set X) (L : ℕ → Label X) (δ : ℕ → ℝ),
      Measurable w ∧ BoundedBranches T w ∧ V ⊆ U ∧
      Tower μ T w V q τ χ W L ∧ FlagFormula μ T L q χ δ ∧
      (∀ i, i < q → δ (i+1) - δ i ≤ (rank {idx i} : ℝ))

namespace RegularSplitting

variable (R : RegularSplitting μ T A U k lam E rank)
    {L N J K' : ℝ≥0} {m : ℕ} {π : X → Fin m → ℝ}

include R in
theorem neutral_flag (ht : Ergodic T μ)
    (hk : 1 ≤ K) (hK : ∀ x ∈ U, ‖A x‖ ≤ K ∧ ‖(A x)⁻¹‖ ≤ K)
    (P : AmbientCharts T.toEquiv U D p f B)
    (F : AmbientDerivative U f (fun x => mat (backwardGen A T x)) M α)
    (hu : 0 < u) (hs : u ≤ 1) (hball : ∀ x ∈ U, closedBall x u ⊆ D x)
    (hT : LipschitzWith L T) (hi : LipschitzWith N T.symm)
    (hπ : LipschitzWith K' π) (hj : AntilipschitzWith J π)
    (hp : ∃ i, 0 < lam i) (i : Fin k) (hz : lam i = 0) :
    ObservedFlag μ T.toEquiv U lam rank := by
  obtain ⟨q, τ, χ, t, idx, H, _⟩ := positive_cuts R.strict hp (Real.log (max 1 (L:ℝ)))
  obtain ⟨hτ, s, hgap, hfast⟩ := H.neutral_gap R.strict i hz
  have hs₀ := hτ.trans hgap
  have bands := R.neutral_bands ht hk hK P F hu hs hball i hz hs₀ hfast
  obtain ⟨ε, v, hε, he, _, hv, C⟩ := bands (τ q) hτ
  obtain ⟨w, Y, hw, hbr, hY, hy, hv', hc⟩ :=
    C.neutral_grid ht T.symm.measurable hv hT hπ hj
  have hflag := R.delayed_flag_of_positive ht hk hK P F hu hs hball hT H (half_pos hs₀)
  have hi' : ∃ M : ℝ, 0 < M ∧ ∀ x y, dist (T.symm x) (T.symm y) ≤ M * dist x y :=
    ⟨max 1 (N:ℝ), zero_lt_one.trans_le (le_max_left _ _), fun x y =>
      (hi.dist_le_mul x y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)⟩
  have hcore : ∀ x, T x ∈ Y ∩ U ↔ x ∈ Y ∩ U := fun x => and_congr (hv' x) (R.inv x)
  have hctrl : ControlAt T.toEquiv (Y ∩ U)
      (fun x y => past T.toEquiv w x =
        past T.toEquiv w y) (rank {i}) (-ε) ε s := by
    obtain ⟨π', c, hm, hb, hc', h1, h⟩ := hc
    exact ⟨π', c, hm, hb, hc', h1, fun x hx y hy => h x hx.1 y hy.1⟩
  obtain ⟨V, hV, G⟩ := hflag.on_neutral ht hi.continuous hi' hw (hY.inter R.set)
    (hy.and R.full) hcore hctrl (by linarith only [hε, he]) hgap (half_lt_self hs₀)
  obtain ⟨W, A', hW, δ, hδ, hr⟩ :=
    G.formula_with_bands ht hi.continuous hw hbr H.count hτ hgap hT hπ hj bands
  refine ⟨q, τ, χ, t, idx, _, H, m, w, V, W, A', δ, hw, hbr,
    hV.trans inter_subset_right, hW, hδ, fun j hj' => ?_⟩
  simpa only [levelRank_succ] using hr j hj'

include R in
/-- No hypothesis on the slower spectrum. -/
theorem observed_flag (ht : Ergodic T μ)
    (hT : Continuous T) (hi : Continuous T.symm)
    (hK : ∀ x, ‖A x‖ ≤ K ∧ ‖(A x)⁻¹‖ ≤ K)
    (P : AmbientCharts T.toEquiv univ D p f B)
    (F : AmbientDerivative univ f (fun x => mat (backwardGen A T x)) M α)
    (hu : 0 < u) (hball : ∀ x, closedBall x u ⊆ D x)
    (hp : ∃ i, 0 < lam i) : ObservedFlag μ T.toEquiv U lam rank := by
  by_cases hn : ∀ i, lam i ≠ 0
  · obtain ⟨q, τ, χ, t, idx, ℓ, cuts, n, w, V, W, A', δ, hw, hbr, _, hV, hW, hδ, hr, _⟩ :=
      R.ambient_entropy ht hT hi hK P F hu hball hp hn
    exact ⟨q, τ, χ, t, idx, ℓ, cuts.toPositiveCuts, n, w, V, W, A', δ, hw, hbr,
      hV, hW, hδ, hr⟩
  obtain ⟨i, hz⟩ : ∃ i, lam i = 0 := by
    by_contra h
    exact hn (fun i hi => h ⟨i, hi⟩)
  obtain ⟨_, _, _, _, _, _, hL, hN, hπ, hj, hk, P', F'⟩ :=
    R.ambient_data hT hi hK P F hu hball
  exact R.neutral_flag ht (le_max_left _ _) hk P' F' (lt_min hu zero_lt_one)
    (min_le_right _ _) (fun x _ => (closedBall_subset_closedBall (min_le_left _ _)).trans
      (hball x)) hL hN hπ hj hp i hz

end RegularSplitting
end LedrappierYoung
