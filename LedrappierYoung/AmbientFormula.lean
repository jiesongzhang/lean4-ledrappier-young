import LedrappierYoung.SpectralFormula

/-!
# The hyperbolic formula with geometric multiplicities

At every regular base point the multiplicity is the dimension of the
corresponding Oseledets space. Equality in the entropy bound is equivalent
to full final conditional dimension in the positive sum.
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

open SmoothDynamics.FastLeaves SmoothDynamics.Subordinate

namespace RegularSplitting

variable (R : RegularSplitting μ T A U k lam E rank)
include R

omit [MetricSpace X] in
theorem singleton_rank {x : X} (hx : x ∈ U) (i : Fin k) :
    rank {i} = Module.finrank ℝ (E i x) := by
  rw [← (R.band {i}).rank x hx]
  change Module.finrank ℝ ↥(⨆ j ∈ ({i} : Finset (Fin k)), E j x) = _
  rw [← Finset.sup_eq_iSup, Finset.sup_singleton]

omit [MetricSpace X] in
theorem dimension_sum {x : X} (hx : x ∈ U) (I : Finset (Fin k)) :
    Module.finrank ℝ (⨆ i ∈ I, E i x : Submodule ℝ (EuclideanSpace ℝ (Fin d))) =
      ∑ i ∈ I, rank {i} := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    have hd : Disjoint (E i x) (⨆ j ∈ I, E j x) :=
      (disjoint_biSup_biSup_compl (R.internal x hx) I).symm.mono_left
        (le_iSup₂ (f := fun j (_ : j ∈ Iᶜ) => E j x) i (Finset.mem_compl.mpr hi))
    have h := Submodule.finrank_sup_add_finrank_inf_eq (E i x) (⨆ j ∈ I, E j x)
    rw [hd.eq_bot] at h
    rw [Finset.iSup_insert, Finset.sum_insert hi, R.singleton_rank hx, ← ih]
    simpa using h

variable [IsProbabilityMeasure μ] [CompactSpace X] [BorelSpace X]

/-- A direct sum over the positive exponents of the given splitting.
The conditional laws are for the same observed past at every level,
intersected with the fast sets at the indicated cutoffs. -/
theorem entropy_dimension (ht : Ergodic T μ)
    (hT : Continuous T) (hi : Continuous T.symm)
    (hK : ∀ x, ‖A x‖ ≤ K ∧ ‖(A x)⁻¹‖ ≤ K)
    (P : AmbientCharts T.toEquiv univ D p f B)
    (F : AmbientDerivative univ f (fun x => mat (backwardGen A T x)) M α)
    (hu : 0 < u) (hball : ∀ x, closedBall x u ⊆ D x)
    (hp : ∃ i, 0 < lam i) (hn : ∀ i, lam i ≠ 0) :
    ∃ (q : ℕ) (τ : ℕ → ℝ) (m : ℕ) (w : X → ℕ × (Fin m → ℤ))
      (W : Set X) (L : ℕ → Label X) (δ : ℕ → ℝ),
      (∀ j, 0 < lam j ↔ j.val < q) ∧ τ q < 0 ∧
      (∀ j, 0 < lam j → τ (j.val+1) < lam j ∧ ∀ l > j, lam l < τ (j.val+1)) ∧
      Measurable w ∧ MeasurableSet W ∧ (∀ᵐ x ∂μ, x ∈ W) ∧ W ⊆ U ∧
      (∀ i, 1 ≤ i → i ≤ q → ∀ x ∈ W, ∀ y ∈ W,
        (L i).l x = (L i).l y ↔ past T.toEquiv w x = past T.toEquiv w y ∧
          y ∈ leaf T.toEquiv (τ i) x) ∧
      δ 0 = 0 ∧ (∀ᵐ x ∂μ, ∀ i, 1 ≤ i → i ≤ q → Exact ((L i).law μ x) (δ i)) ∧
      ksEntropy μ T = ((∑ j : Fin k with 0 < lam j,
        lam j * (δ (j.val+1) - δ j.val) : ℝ) : EReal) ∧
      ∀ x ∈ U,
        (∀ j, 0 < lam j → 0 ≤ δ (j.val+1) - δ j.val ∧
          δ (j.val+1) - δ j.val ≤ Module.finrank ℝ (E j x) ∧
          flagEntropy μ T.toEquiv L (j.val+1) - flagEntropy μ T.toEquiv L j.val =
            lam j * (δ (j.val+1) - δ j.val)) ∧
        let S := Finset.univ.filter (fun j => 0 < lam j)
        let bound := ∑ j ∈ S, lam j * Module.finrank ℝ (E j x)
        ksEntropy μ T ≤ (bound : EReal) ∧
        (ksEntropy μ T = (bound : EReal) ↔ δ q =
          Module.finrank ℝ (⨆ j ∈ S, E j x : Submodule ℝ (EuclideanSpace ℝ (Fin d)))) := by
  obtain ⟨q, τ, m, w, W, L, δ, hq, hlast, hcut, hw, hW, hf, hs, ha, h₀, he, hj, hsum, hR⟩ :=
    (R.ambient_entropy ht hT hi hK P F hu hball hp hn).entropy_dimension
  refine ⟨q, τ, m, w, W, L, δ, hq, hlast, hcut, hw, hW, hf, hs, ha, h₀, he, hsum, ?_⟩
  intro x hx
  dsimp only at hR ⊢
  rw [R.dimension_sum hx, Nat.cast_sum]
  simp_rw [← R.singleton_rank hx]
  exact ⟨hj, hR⟩

end RegularSplitting
end LedrappierYoung
