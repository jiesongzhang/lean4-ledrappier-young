import LedrappierYoung.AmbientEntropy

/-!
# The entropy sum indexed by the actual positive spectrum

Expose the conditional laws, their atoms on a common conull set, and
the increments at the original spectral indices.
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

theorem PositiveCuts.sum_positive {ℓ : ℝ} (H : PositiveCuts lam q τ χ t idx ℓ)
    {g : ℕ → ℝ} {h : Fin k → ℝ} (he : ∀ i, i < q → g i = h (idx i)) :
    ∑ i ∈ Finset.range q, g i = ∑ j : Fin k with 0 < lam j, h j := by
  apply Finset.sum_bij (fun i _ => idx i)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (H.positives _).mpr
      ((H.indices _ (Finset.mem_range.mp hi)).trans_lt (Finset.mem_range.mp hi))⟩
  · intro i hi j hj hij
    rw [← H.indices i (Finset.mem_range.mp hi), ← H.indices j (Finset.mem_range.mp hj), hij]
  · intro j hj
    have h := (H.positives j).mp (Finset.mem_filter.mp hj).2
    exact ⟨j.val, Finset.mem_range.mpr h, Fin.ext (H.indices _ h)⟩
  · exact fun i hi => he i (Finset.mem_range.mp hi)

theorem SpectralCuts.sum_positive {ℓ : ℝ} (H : SpectralCuts lam q τ χ t idx ℓ)
    {g : ℕ → ℝ} {h : Fin k → ℝ} (he : ∀ i, i < q → g i = h (idx i)) :
    ∑ i ∈ Finset.range q, g i = ∑ j : Fin k with 0 < lam j, h j :=
  H.toPositiveCuts.sum_positive he

variable [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure μ]

theorem HyperbolicFlag.entropy_dimension {T : X ≃ X} (H : HyperbolicFlag μ T U lam rank) :
    ∃ (q : ℕ) (τ : ℕ → ℝ) (m : ℕ) (w : X → ℕ × (Fin m → ℤ))
      (W : Set X) (L : ℕ → Label X) (δ : ℕ → ℝ),
      (∀ j, 0 < lam j ↔ j.val < q) ∧ τ q < 0 ∧
      (∀ j, 0 < lam j → τ (j.val+1) < lam j ∧ ∀ l > j, lam l < τ (j.val+1)) ∧
      Measurable w ∧ MeasurableSet W ∧ (∀ᵐ x ∂μ, x ∈ W) ∧ W ⊆ U ∧
      (∀ i, 1 ≤ i → i ≤ q → ∀ x ∈ W, ∀ y ∈ W,
        (L i).l x = (L i).l y ↔ past T w x = past T w y ∧ y ∈ leaf T (τ i) x) ∧
      δ 0 = 0 ∧ (∀ᵐ x ∂μ, ∀ i, 1 ≤ i → i ≤ q → Exact ((L i).law μ x) (δ i)) ∧
      (∀ j, 0 < lam j → 0 ≤ δ (j.val+1) - δ j.val ∧
        δ (j.val+1) - δ j.val ≤ (rank {j} : ℝ) ∧
        flagEntropy μ T L (j.val+1) - flagEntropy μ T L j.val =
          lam j * (δ (j.val+1) - δ j.val)) ∧
      ksEntropy μ T = ((∑ j : Fin k with 0 < lam j,
        lam j * (δ (j.val+1) - δ j.val) : ℝ) : EReal) ∧
      let R := ∑ j : Fin k with 0 < lam j, lam j * rank {j}
      ksEntropy μ T ≤ (R : EReal) ∧
      (ksEntropy μ T = (R : EReal) ↔ δ q = ∑ j : Fin k with 0 < lam j, (rank {j} : ℝ)) := by
  obtain ⟨q, τ, χ, t, idx, _, cuts, m, w, V, W, L, δ, hw, _, _, hV, hL, hδ, hr, hR⟩ := H
  have hsum := cuts.sum_positive (g := fun i => χ (i+1) * (δ (i+1) - δ i))
    (h := fun j => lam j * (δ (j.val+1) - δ j.val))
    (fun i hi => by rw [cuts.indices i hi, cuts.rates i hi])
  have hbound := cuts.sum_positive (g := fun i => χ (i+1) * (rank {idx i} : ℝ))
    (h := fun j => lam j * (rank {j} : ℝ)) (fun i hi => by rw [cuts.rates i hi])
  have hdim := cuts.sum_positive (g := fun i => (rank {idx i} : ℝ))
    (h := fun j => (rank {j} : ℝ)) (fun _ _ => rfl)
  refine ⟨q, τ, m, w, W, L, δ, cuts.positives, cuts.last, ?_, hw, hL.measurable,
    hL.full, hL.subset.trans hV, ?_, hδ.zero, hδ.exact, ?_, ?_, ?_⟩
  · intro j hj
    have h := (cuts.positives j).mp hj
    have hi : idx j.val = j := Fin.ext (cuts.indices _ h)
    have h₁ := (max_lt_iff.mp (cuts.gap _ h)).2
    have h₂ := cuts.slower _ h
    rw [cuts.rates _ h, hi] at h₁
    rw [hi] at h₂
    exact ⟨h₁, h₂⟩
  · intro i hi hiq x hx y hy
    rw [hL.on_core i hiq x hx y hy, relation, ite_eq_right (by omega : i ≠ 0)]
  · intro j hj
    have h := (cuts.positives j).mp hj
    have hi : idx j.val = j := Fin.ext (cuts.indices _ h)
    have h₁ := hr _ h
    have h₂ := hδ.step _ h
    rw [hi] at h₁
    rw [cuts.rates _ h, hi] at h₂
    exact ⟨hδ.nonneg _ h, h₁, h₂⟩
  · rw [hδ.total, hsum]
  · dsimp only at hR ⊢
    rw [hbound, hdim] at hR
    exact hR

end LedrappierYoung
