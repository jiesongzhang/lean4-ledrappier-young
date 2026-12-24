import LedrappierYoung.HyperbolicFlag
import LedrappierYoung.AmbientEmbedding
import LedrappierYoung.AmbientLipschitz

/-!
# Entropy and dimensions from ambient charts in the hyperbolic case

The ambient coordinate changes need not preserve the splitting. Both
the observation and its branching bound are constructed. The conclusion
describes the conditional measures on the constructed past and fast
leaf intersections. It makes no assertion of plaque openness.
-/

open MeasureTheory Set Filter ErgodicTheory Metric
open InvariantGraphs InvariantGraphs.LedrappierYoung ErgodicTheory.Entropy
open scoped Matrix.Norms.L2Operator NNReal

namespace LedrappierYoung

open Recurrent

variable {X : Type} [MeasurableSpace X] [MetricSpace X] {μ : Measure X}
    {d k : ℕ} {T : X ≃ᵐ X} {A : X → Matrix (Fin d) (Fin d) ℝ}
    {U : Set X} {lam : Fin k → ℝ} {rank : Finset (Fin k) → ℕ}
    {E : Fin k → X → Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    {D : X → Set X} {p : X → X → EuclideanSpace ℝ (Fin d)}
    {f : X → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {B K M α u ζ : ℝ} {q : ℕ} {τ χ t : ℕ → ℝ} {idx : ℕ → Fin k}

local notation "mat" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)

variable [IsProbabilityMeasure μ] [CompactSpace X] [BorelSpace X]

omit [IsProbabilityMeasure μ] [BorelSpace X] in
/-- The same restricted charts and global metric estimates work for any
choice of observation on the regular splitting. -/
theorem RegularSplitting.ambient_data (R : RegularSplitting μ T A U k lam E rank)
    (hT : Continuous T) (hi : Continuous T.symm)
    (hK : ∀ x, ‖A x‖ ≤ K ∧ ‖(A x)⁻¹‖ ≤ K)
    (P : AmbientCharts T.toEquiv univ D p f B)
    (F : AmbientDerivative univ f (fun x => mat (backwardGen A T x)) M α)
    (hu : 0 < u) (hball : ∀ x, closedBall x u ⊆ D x) :
    ∃ (L N : ℝ≥0) (m : ℕ) (π : X → Fin m → ℝ) (J J' : ℝ≥0),
      LipschitzWith L T ∧ LipschitzWith N T.symm ∧
      LipschitzWith J π ∧ AntilipschitzWith J' π ∧
      (∀ x ∈ U, ‖A x‖ ≤ max 1 K ∧ ‖(A x)⁻¹‖ ≤ max 1 K) ∧
      AmbientCharts T.toEquiv U D p f B ∧
      AmbientDerivative U f (fun x => mat (backwardGen A T x)) M α := by
  have hb (x) (v : EuclideanSpace ℝ (Fin d)) :
      ‖mat (backwardGen A T x) v‖ ≤ max 1 K * ‖v‖ ∧
      ‖v‖ ≤ max 1 K * ‖mat (backwardGen A T x) v‖ := by
    let y := T.symm x
    have h₁ : ‖mat (A y)‖ ≤ max 1 K := by
      rw [Matrix.l2_opNorm_toEuclideanCLM]
      exact (hK y).1.trans (le_max_right _ _)
    have h₂ : ‖mat (A y)⁻¹‖ ≤ max 1 K := by
      rw [Matrix.l2_opNorm_toEuclideanCLM]
      exact (hK y).2.trans (le_max_right _ _)
    refine ⟨((mat (A y)⁻¹).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)), ?_⟩
    have h := ((mat (A y)).le_opNorm (mat (A y)⁻¹ v)).trans
      (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
    rw [matrix_right ((R.band ∅).det y)] at h
    exact h
  obtain ⟨L,N,hL,hN⟩ := P.bilipschitz F hu hball (le_max_left 1 K) hb hT hi
  obtain ⟨m,π,J,J',hπ,hj⟩ := P.embedding hu hball
  have P' : AmbientCharts T.toEquiv U D p f B :=
    ⟨P.past, P.coord, P.maps, P.size, fun x _ => P.origin x trivial,
      fun x _ => P.covers x trivial, fun x _ => P.step x trivial, fun x _ => P.read x trivial,
      fun x _ => P.write x trivial⟩
  have F' : AmbientDerivative U f (fun x => mat (backwardGen A T x)) M α :=
    ⟨F.size, F.exponent, fun x _ => F.diff x trivial,
      fun x _ => F.linear x trivial, fun x _ => F.holder x trivial⟩
  have hk (x : X) (_ : x ∈ U) : ‖A x‖ ≤ max 1 K ∧ ‖(A x)⁻¹‖ ≤ max 1 K :=
    ⟨(hK x).1.trans (le_max_right _ _), (hK x).2.trans (le_max_right _ _)⟩
  exact ⟨L, N, m, π, J, J', hL, hN, hπ, hj, hk, P', F'⟩

/-- Use a given regular splitting to identify the spectrum occurring in
the entropy formula. The global Lipschitz estimates and embedding needed
for coding follow from the local charts. -/
theorem RegularSplitting.ambient_entropy (R : RegularSplitting μ T A U k lam E rank)
    (ht : Ergodic T μ)
    (hT : Continuous T) (hi : Continuous T.symm)
    (hK : ∀ x, ‖A x‖ ≤ K ∧ ‖(A x)⁻¹‖ ≤ K)
    (P : AmbientCharts T.toEquiv univ D p f B)
    (F : AmbientDerivative univ f (fun x => mat (backwardGen A T x)) M α)
    (hu : 0 < u) (hball : ∀ x, closedBall x u ⊆ D x)
    (hp : ∃ i, 0 < lam i) (hn : ∀ i, lam i ≠ 0) :
    HyperbolicFlag μ T.toEquiv U lam rank := by
  obtain ⟨_, _, _, _, _, _, hL, hN, hπ, hj, hk, P', F'⟩ :=
    R.ambient_data hT hi hK P F hu hball
  exact R.hyperbolic_flag ht (le_max_left _ _) hk P' F' (lt_min hu zero_lt_one)
    (min_le_right _ _) (fun x _ => (closedBall_subset_closedBall (min_le_left _ _)).trans
      (hball x)) hL hN hπ hj hp hn

/-- Construct the Oseledets splitting from the bounded generator. For a
spectrum without zero and with a positive exponent the constructed
flag realizes the entropy and the exact conditional dimensions. -/
theorem ambient_entropy (ht : Ergodic T μ)
    (hT : Continuous T) (hi : Continuous T.symm)
    (hA : ∀ x, (A x).det ≠ 0) (hm : Measurable A)
    (hK : ∀ x, ‖A x‖ ≤ K ∧ ‖(A x)⁻¹‖ ≤ K)
    (P : AmbientCharts T.toEquiv univ D p f B)
    (F : AmbientDerivative univ f (fun x => mat (backwardGen A T x)) M α)
    (hu : 0 < u) (hball : ∀ x, closedBall x u ⊆ D x) :
    ∃ k lam E rank U, RegularSplitting μ T A U k lam E rank ∧
      ((∃ i, 0 < lam i) → (∀ i, lam i ≠ 0) → HyperbolicFlag μ T.toEquiv U lam rank) := by
  obtain ⟨k, lam, E, rank, U, R⟩ := bounded_splitting ht A hA hm hK
  exact ⟨k, lam, E, rank, U, R, R.ambient_entropy ht hT hi hK P F hu hball⟩

end LedrappierYoung
