import LedrappierYoung.HausdorffSection

/-!
# Open neighborhoods of Hausdorff null sets

At any fixed positive scale a Hausdorff null set has open covers of
arbitrarily small cost. Their unions have the same content bound.
-/

open MeasureTheory Metric Set
open scoped ENNReal

namespace LedrappierYoung

/-- Enlarge a Hausdorff null set to an open set with small content
at the prescribed scale. The null set need not be measurable. -/
theorem exists_open_content {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {n : ℕ} (hn : 0 < n) {s : Set X} (hs : (μH[(n : ℝ)] : Measure X) s = 0)
    {r ε : ℝ≥0∞} (hr : 0 < r) (he : 0 < ε) :
    ∃ U : Set X, IsOpen U ∧ s ⊆ U ∧ openContent X hn r U < ε := by
  rw [Measure.hausdorffMeasure, ← OuterMeasure.coe_mkMetric] at hs
  simp_rw [ENNReal.rpow_natCast] at hs
  have hsmall : openContent X hn r s < ε :=
    (openContent_le_mkMetric hn hr s).trans_lt (hs.trans_lt he)
  have hcost (u : Set X) (hu : ¬ IsOpen u) : openCost n r u = ∞ := by
    simp [openCost, hu]
  unfold openContent at hsmall
  rw [OuterMeasure.ofFunction_eq_iInf_mem _ _ hcost] at hsmall
  obtain ⟨t, ht⟩ := iInf_lt_iff.mp hsmall
  obtain ⟨ho, ht⟩ := iInf_lt_iff.mp ht
  obtain ⟨hcover, hc⟩ := iInf_lt_iff.mp ht
  refine ⟨⋃ i, t i, isOpen_iUnion ho, hcover, ?_⟩
  unfold openContent
  rw [OuterMeasure.ofFunction_apply]
  exact lt_of_le_of_lt (iInf₂_le t (Subset.rfl : (⋃ i, t i) ⊆ ⋃ i, t i)) hc

end LedrappierYoung
