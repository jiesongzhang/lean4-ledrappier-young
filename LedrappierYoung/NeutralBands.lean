import LedrappierYoung.SpectralPast

/-!
# Transverse coordinates at a zero Lyapunov exponent

The gap below zero supplies a negative cutoff independent of the precision.
The fast rate can also be fixed while the two middle rates approach zero.
-/

open MeasureTheory Set ErgodicTheory Metric
open scoped Matrix.Norms.L2Operator

namespace LedrappierYoung.RegularSplitting

variable {X : Type} [MeasurableSpace X] [MetricSpace X] {μ : Measure X}
    {d k : ℕ} {T : X ≃ᵐ X} {A : X → Matrix (Fin d) (Fin d) ℝ}
    {U : Set X} {lam : Fin k → ℝ} {rank : Finset (Fin k) → ℕ}
    {E : Fin k → X → Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    {D : X → Set X} {p : X → X → EuclideanSpace ℝ (Fin d)}
    {f : X → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {B K M α u t : ℝ}

local notation "mat" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)

variable [IsProbabilityMeasure μ] (R : RegularSplitting μ T A U k lam E rank)

include R in
/-- The zero space gives arbitrarily narrow bands with a fixed fast rate,
including when the negative spectral block is empty. -/
theorem neutral_bands (ht : Ergodic T μ)
    (hk : 1 ≤ K) (hK : ∀ x ∈ U, ‖A x‖ ≤ K ∧ ‖(A x)⁻¹‖ ≤ K)
    (P : AmbientCharts T.toEquiv U D p f B)
    (F : AmbientDerivative U f (fun x => mat (backwardGen A T x)) M α)
    (hu : 0 < u) (hs : u ≤ 1) (hball : ∀ x ∈ U, closedBall x u ⊆ D x)
    (i : Fin k) (hzero : lam i = 0) (htpos : 0 < t) (hfast : ∀ j < i, t < lam j) :
    ∀ p : ℝ, 0 < p → ∃ ε τ : ℝ, 0 < ε ∧ 3 * ε < p ∧ 2 * ε < t ∧ τ < 0 ∧
      Recurrent.LocalControl μ T.toEquiv (rank {i}) τ (-ε) ε t 1 := by
  have hneg : ∀ j > i, lam j < 0 := fun _ hj => (R.strict hj).trans_eq hzero
  obtain ⟨b, ξ, τ, _, hband, hlow, hτ⟩ := slower_interval hneg
  have hslow (j : Fin k) (hj : j > i) : lam j < τ := by
    linarith only [hlow, (hband j (Finset.mem_Ioi.mpr hj)).2]
  intro r hr
  obtain ⟨ε, hε, hsmall⟩ := exists_between
    (lt_min (show 0 < r / 3 by linarith only [hr]) (lt_min (half_pos htpos) (neg_pos.mpr hτ)))
  obtain ⟨hr', hrest⟩ := lt_min_iff.mp hsmall
  obtain ⟨ht', hτ'⟩ := lt_min_iff.mp hrest
  refine ⟨ε, τ, hε, by linarith only [hr'], by linarith only [ht'], hτ, ?_⟩
  exact (R.local_estimates_nonneg (a := -ε) (a' := ε) ht hk hK P F hu hs hball i
    hzero.ge hfast hslow
    (by linarith only [hτ']) (by linarith only [hε, hzero])
    (by linarith only [hε, hzero]) (by linarith only [ht', htpos]) zero_lt_one).control

end LedrappierYoung.RegularSplitting
