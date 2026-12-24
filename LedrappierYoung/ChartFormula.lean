import LedrappierYoung.PesinCharts

/-!
# Entropy and full conditional dimension

The rank bounds on the individual increments make the entropy deficit
a sum of nonnegative terms. It vanishes precisely when the final
conditional dimension equals the sum of the middle block dimensions.
-/

open MeasureTheory InvariantGraphs InvariantGraphs.LedrappierYoung ErgodicTheory.Entropy

namespace LedrappierYoung.Recurrent

variable {X I : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ X}
    {U : Set X} {ρ : X → ℝ} {q : ℕ} {τ χ : ℕ → ℝ} {m : ℕ → ℕ}

/-- The equality criterion uses the dimension bounds alone. -/
theorem entropy_bound_of_flag {L : ℕ → Label X} {δ : ℕ → ℝ}
    (h : FlagFormula μ T L q χ δ) (hd : ∀ i, i < q → δ (i+1) - δ i ≤ m (i+1))
    (hp : ∀ i, i < q → 0 < χ (i+1)) :
    let R := ∑ i ∈ Finset.range q, χ (i+1) * m (i+1)
    ksEntropy μ T ≤ (R : EReal) ∧
    (ksEntropy μ T = (R : EReal) ↔ δ q = ∑ i ∈ Finset.range q, (m (i+1) : ℝ)) := by
  let d (i : ℕ) := (m (i+1) : ℝ) - (δ (i+1) - δ i)
  have hn (i) (hi : i ∈ Finset.range q) : 0 ≤ d i :=
    sub_nonneg.mpr (hd i (Finset.mem_range.mp hi))
  have hw (i) (hi : i ∈ Finset.range q) : 0 ≤ χ (i+1) * d i :=
    mul_nonneg (hp i (Finset.mem_range.mp hi)).le (hn i hi)
  have he : (∑ i ∈ Finset.range q, χ (i+1) * d i) = 0 ↔
      (∑ i ∈ Finset.range q, d i) = 0 := by
    rw [Finset.sum_eq_zero_iff_of_nonneg hw, Finset.sum_eq_zero_iff_of_nonneg hn]
    exact ⟨fun hf i hi =>
      (mul_eq_zero.mp (hf i hi)).resolve_left (hp i (Finset.mem_range.mp hi)).ne',
      fun hf i hi => by rw [hf i hi, mul_zero]⟩
  have hg := Finset.sum_nonneg hw
  simp only [d, mul_sub (χ _) (↑(m _))] at he hg
  rw [Finset.sum_sub_distrib] at hg
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_range_sub, h.zero, sub_zero] at he
  dsimp only
  rw [h.total, EReal.coe_le_coe_iff, EReal.coe_eq_coe_iff]
  refine ⟨sub_nonneg.mp hg, ?_⟩
  rw [eq_comm, ← sub_eq_zero, he, sub_eq_zero, eq_comm]

/-- This implication works for both finite and countable observations. -/
theorem Realized.entropy_dimension [MeasurableSpace I] [StandardBorelSpace I] [Countable I]
    {w : X → I} {s : ℝ} (H : Realized μ T w U q τ χ m s)
    (hp : ∀ i, i < q → 0 < χ (i+1)) :
    ∃ (L : ℕ → Label X) (δ : ℕ → ℝ), FlagFormula μ T L q χ δ ∧
      (∀ i, i < q → δ (i+1) - δ i ≤ m (i+1)) ∧
      let R := ∑ i ∈ Finset.range q, χ (i+1) * m (i+1)
      ksEntropy μ T ≤ (R : EReal) ∧
      (ksEntropy μ T = (R : EReal) ↔ δ q = ∑ i ∈ Finset.range q, (m (i+1) : ℝ)) := by
  obtain ⟨_, L, _, _, δ, h, hd⟩ := H
  exact ⟨L, δ, h, hd, entropy_bound_of_flag h hd hp⟩

/-- A direct statement for charts with a uniform lower tracking radius.
The labels and their exact conditional dimensions are constructed. -/
theorem PesinCharts.entropy_dimension (G : PesinCharts μ T U ρ q τ χ m)
    (ht : Ergodic T μ) (hi : Continuous T.symm) (hm : HasMesh X)
    {ε : ℝ} (he : 0 < ε) (hr : ∀ x, ε ≤ ρ x) :
    ∃ (L : ℕ → Label X) (δ : ℕ → ℝ), δ 0 = 0 ∧
      (∀ᵐ x ∂μ, ∀ i, 1 ≤ i → i ≤ q → Exact ((L i).law μ x) (δ i)) ∧
      (∀ i, i < q → 0 ≤ δ (i+1) - δ i ∧ δ (i+1) - δ i ≤ m (i+1)) ∧
      ksEntropy μ T = ((∑ i ∈ Finset.range q, χ (i+1) * (δ (i+1) - δ i) : ℝ) : EReal) ∧
      let R := ∑ i ∈ Finset.range q, χ (i+1) * m (i+1)
      ksEntropy μ T ≤ (R : EReal) ∧
      (ksEntropy μ T = (R : EReal) ↔ δ q = ∑ i ∈ Finset.range q, (m (i+1) : ℝ)) := by
  obtain ⟨_, _, _, _, h⟩ := G.finite_formula ht hi hm zero_lt_one he hr
  obtain ⟨L, δ, H, hd, hR⟩ := h.entropy_dimension fun i h => (max_lt_iff.mp (G.gap i h)).1
  exact ⟨L, δ, H.zero, H.exact, fun i h => ⟨H.nonneg i h, hd i h⟩, H.total, hR⟩

end LedrappierYoung.Recurrent
