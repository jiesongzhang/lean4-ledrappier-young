import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic.Positivity

/-!
# A compact block of positive measure

Two measurable controls can be bounded simultaneously on a compact
part of a conull set. Neither control requires an integrability bound.
-/

open Filter MeasureTheory Set

namespace LedrappierYoung

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {Y : Set X} {ρ C : X → ℝ}

/-- Select a compact block with a uniform lower bound for the tracking
radius and a uniform upper bound for the prefactor. -/
theorem compact_block (hY : MeasurableSet Y) (hf : ∀ᵐ x ∂μ, x ∈ Y)
    (hm : Measurable ρ) (hp : ∀ x, 0 < ρ x) (hc : Measurable C) :
    ∃ (K : Set X) (r D : ℝ), IsCompact K ∧ 0 < μ K ∧ K ⊆ Y ∧ 0 < r ∧ 0 < D ∧
      (∀ z ∈ K, r ≤ ρ z) ∧ (∀ z ∈ K, C z ≤ D) := by
  let S (n : ℕ) := Y ∩ {x | (ρ x)⁻¹ ≤ (n : ℝ) + 1} ∩ {x | C x ≤ (n : ℝ) + 1}
  have hpos : ∃ n : ℕ, 0 < μ (S n) := by
    by_contra hn
    have hnull : ∀ᵐ x ∂μ, ∀ n : ℕ, x ∉ S n := by
      refine ae_all_iff.mpr fun n => ae_iff.mpr ?_
      simpa using (nonpos_iff_eq_zero.mp (not_lt.mp fun h => hn ⟨n, h⟩) : μ (S n) = 0)
    obtain ⟨x, hx, hx'⟩ := (hf.and hnull).exists
    obtain ⟨n, hn'⟩ := exists_nat_gt (max (ρ x)⁻¹ (C x))
    have h := hn'.le.trans (le_add_of_nonneg_right zero_le_one)
    exact hx' n ⟨⟨hx, (le_max_left _ _).trans h⟩, (le_max_right _ _).trans h⟩
  obtain ⟨n, hn⟩ := hpos
  have hs : MeasurableSet (S n) :=
    (hY.inter (measurableSet_le hm.inv measurable_const)).inter (measurableSet_le hc measurable_const)
  obtain ⟨K, hsub, hK, hμ⟩ := hs.exists_lt_isCompact hn
  have hd : 0 < (n : ℝ) + 1 := by positivity
  exact ⟨K, ((n : ℝ) + 1)⁻¹, (n : ℝ) + 1, hK, hμ, fun _ hz => (hsub hz).1.1,
    inv_pos.mpr hd, hd, fun z hz => (inv_le_comm₀ hd (hp z)).mpr (hsub hz).1.2,
    fun _ hz => (hsub hz).2⟩

end LedrappierYoung
