import LedrappierYoung.SubordinateFormula
import LedrappierYoung.FastPartitionTest
import LedrappierYoung.LocalLaw

/-!
# The dimension formula for other fast partitions

The local comparison does not require the new labels to come from our
grid. Their conditional laws agree with the constructed laws up to a
positive factor near the base point. The partial entropies in the
increment identity are those of the constructed increasing flag.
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

theorem FastPartition.proportional {T : X ≃ X} {χ : ℝ} {L M : Label X}
    (hL : FastPartition μ T χ L) (hM : FastPartition μ T χ M) (hi : Continuous T.symm) :
    ∀ᵐ x ∂μ, ∃ r c : ℝ, 0 < r ∧ 0 < c ∧ ∀ s : Set X, MeasurableSet s →
      s ⊆ ball x r → (M.law μ x).real s = c * (L.law μ x).real s := by
  obtain ⟨W, hW, hg⟩ := hL.agree hM hi
  exact local_law_proportional hW hg

theorem FastPartition.exact {T : X ≃ X} {χ δ : ℝ} {L M : Label X}
    (hL : FastPartition μ T χ L) (hM : FastPartition μ T χ M) (hi : Continuous T.symm)
    (hd : ∀ᵐ x ∂μ, Exact (L.law μ x) δ) :
    ∀ᵐ x ∂μ, Exact (M.law μ x) δ := by
  obtain ⟨W, hW, hg⟩ := hL.agree hM hi
  exact local_dimension_transfer hW hg hd

/-- Each positive exponent has a well-defined conditional dimension
for every label passing the local fast partition test at that exponent.
The existentially quantified flag witnesses that the class is nonempty. -/
theorem RegularSplitting.intrinsic_dimensions (R : RegularSplitting μ T A U k lam E rank)
    (ht : Ergodic T μ)
    (hT : Continuous T) (hi : Continuous T.symm)
    (hK : ∀ x, ‖A x‖ ≤ K ∧ ‖(A x)⁻¹‖ ≤ K)
    (P : AmbientCharts T.toEquiv univ D p f B)
    (F : AmbientDerivative univ f (fun x => mat (backwardGen A T x)) M α)
    (hu : 0 < u) (hball : ∀ x, closedBall x u ⊆ D x)
    (hp : ∃ i, 0 < lam i) (hn : ∀ i, lam i ≠ 0) :
    ∃ (L : ℕ → Label X) (δ : ℕ → ℝ), δ 0 = 0 ∧
      (∀ j, 0 < lam j → FastPartition μ T.toEquiv (lam j) (L (j.val+1)) ∧
        (∀ Q : Label X, FastPartition μ T.toEquiv (lam j) Q →
          ∀ᵐ x ∂μ, Exact (Q.law μ x) (δ (j.val+1))) ∧
        0 ≤ δ (j.val+1) - δ j.val ∧
        (∀ x ∈ U, δ (j.val+1) - δ j.val ≤ Module.finrank ℝ (E j x)) ∧
        flagEntropy μ T.toEquiv L (j.val+1) - flagEntropy μ T.toEquiv L j.val =
          lam j * (δ (j.val+1) - δ j.val)) ∧
      ksEntropy μ T = ((∑ j : Fin k with 0 < lam j,
        lam j * (δ (j.val+1) - δ j.val) : ℝ) : EReal) := by
  obtain ⟨_, _, h⟩ := R.subordinate_entropy_dimension ht hT hi hK P F hu hball hp hn
  obtain ⟨L, δ, hzero, hstep, hsum⟩ := h.fast_partitions
  refine ⟨L, δ, hzero, ?_, hsum⟩
  intro j hj
  obtain ⟨hL, hd, he⟩ := hstep j hj
  exact ⟨hL, fun _ hQ => hL.exact hQ hi hd, he⟩

end LedrappierYoung
