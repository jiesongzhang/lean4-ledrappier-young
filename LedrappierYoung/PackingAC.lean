import LedrappierYoung.VolumePacking
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Absolute continuity from repeated comparisons on finite sections

The reference measure may be infinite on every neighbourhood. On each
finite section use outer regularity of its restriction, and pack good
cylinders into an open neighbourhood of a null set. The comparison
constant and finite section may both depend on the point.
-/

open MeasureTheory Set Filter
open scoped ENNReal

namespace LedrappierYoung

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Frequent comparison with shrinking pieces inside finite sections
implies absolute continuity with respect to the reference measure. -/
theorem packing_ac {P V : Measure X} [IsProbabilityMeasure P]
    {a D : ℕ → X → Set X} {F : ℕ → Set X} {good : ℕ → X → Prop}
    (ha : ∀ n y, MeasurableSet (a n y)) (hmem : ∀ n y, y ∈ a n y)
    (htree : ∀ n m y z, n ≤ m → z ∉ a n y → Disjoint (a n y) (a m z))
    (hD : ∀ n y, MeasurableSet (D n y))
    (hsmall : ∀ y, ∀ U : Set X, IsOpen U → y ∈ U → ∀ᶠ n in atTop, D n y ⊆ U)
    (hf : ∀ k, V (F k) ≠ ∞)
    (hdisj : ∀ n m y z, good n y → good m z → n ≤ m → z ∉ a n y →
      Disjoint (D n y) (D m z))
    (hfreq : ∀ᵐ y ∂P, ∃ k : ℕ, ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∃ᶠ n in atTop, good n y ∧ 0 < P (a n y) ∧
        P (a n y) ≤ C * V (D n y) ∧ D n y ⊆ F k) :
    P ≪ V := by
  intro N hN
  let B (k l : ℕ) := {y | y ∈ N ∧ ∃ᶠ n in atTop, good n y ∧ 0 < P (a n y) ∧
    P (a n y) ≤ (l : ℝ≥0∞) * V (D n y) ∧ D n y ⊆ F k}
  have hz (k l : ℕ) : P (B k l) = 0 := by
    let W := (l : ℝ≥0∞) • V.restrict (F k)
    let : IsFiniteMeasure W := by
      refine ⟨?_⟩
      unfold W
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
      exact (ENNReal.mul_ne_top (ENNReal.natCast_ne_top l) (hf k)).lt_top
    have hn : W N = 0 := by
      have h : V.restrict (F k) N = 0 := Measure.absolutelyContinuous_restrict hN
      unfold W
      rw [smul_apply, smul_eq_mul, h, mul_zero]
    apply nonpos_iff_eq_zero.mp
    rw [← hn, N.measure_eq_iInf_isOpen W]
    refine le_iInf fun U => le_iInf fun hNU => le_iInf fun hU => ?_
    unfold W
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply hU.measurableSet]
    let ok (n : ℕ) (y : X) := good n y ∧ 0 < P (a n y) ∧
      P (a n y) ≤ (l : ℝ≥0∞) * V (D n y) ∧ D n y ⊆ U ∩ F k
    refine volume_packing (D := D) (good := ok) ha hmem htree ?_ ?_ ?_
    · intro y hy
      obtain ⟨n, hn, hsub⟩ := (hy.2.and_eventually (hsmall y U hU (hNU hy.1))).exists
      exact ⟨n, hn.1, hn.2.1, hn.2.2.1, subset_inter hsub hn.2.2.2⟩
    · intro n y _ hy
      exact ⟨hy.2.1, hy.2.2.1, hD n y, hy.2.2.2⟩
    · exact fun n m y z _ hy _ hz => hdisj n m y z hy.1 hz.1
  have ha' : ∀ᵐ y ∂P, ∀ k l : ℕ, y ∉ B k l :=
    ae_all_iff.mpr fun k => ae_all_iff.mpr fun l => measure_eq_zero_iff_ae_notMem.mp (hz k l)
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [hfreq, ha'] with y hy havoid hyN
  obtain ⟨k, C, hC, h⟩ := hy
  obtain ⟨l, hl⟩ := ENNReal.exists_nat_gt hC
  refine havoid k l ⟨hyN, h.mono ?_⟩
  intro n hn
  exact ⟨hn.1, hn.2.1, hn.2.2.1.trans (mul_le_mul' hl.le le_rfl), hn.2.2.2⟩

end LedrappierYoung
