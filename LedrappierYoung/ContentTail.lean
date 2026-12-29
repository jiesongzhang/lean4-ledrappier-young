import LedrappierYoung.HausdorffSection
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Hausdorff-null tails of covers at shrinking scales

At any fixed scale the Hausdorff outer content is bounded on every
sufficiently late set by its finer open content. Borel–Cantelli at
each fixed scale therefore controls the Hausdorff measure of the limsup.
-/

open MeasureTheory Metric Filter Set
open scoped ENNReal

namespace LedrappierYoung

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {n : ℕ}

/-- Summable open contents at reciprocal scales suffice, without
measurability of the individual sets. -/
theorem hausdorff_tail_null_of_tsum (hn : 0 < n) (U : ℕ → Set X)
    (h : (∑' k : ℕ, openContent X hn (k : ℝ≥0∞)⁻¹ (U k)) ≠ ∞) :
    (μH[(n : ℝ)] : Measure X) (⋂ N : ℕ, ⋃ k ≥ N, U k) = 0 := by
  rw [Measure.hausdorffMeasure, ← OuterMeasure.coe_mkMetric]
  simp_rw [ENNReal.rpow_natCast]
  rw [OuterMeasure.mkMetric, OuterMeasure.mkMetric'.eq_iSup_nat, OuterMeasure.iSup_apply]
  refine bot_unique (iSup_le fun i => ?_)
  let c := fun s : Set X => ediam s ^ n
  let ν := OuterMeasure.mkMetric'.pre c (i : ℝ≥0∞)⁻¹
  let V := fun k : ℕ => if i ≤ k then U k else ∅
  have hb (k : ℕ) : ν (V k) ≤ openContent X hn (k : ℝ≥0∞)⁻¹ (U k) := by
    by_cases hk : i ≤ k
    · rw [show V k = U k from ite_eq_left hk]
      exact (OuterMeasure.mkMetric'.mono_pre_nat c hk (U k)).trans
        (pre_le_openContent hn (k : ℝ≥0∞)⁻¹ (U k))
    · simp [V, hk]
  have hsum : (∑' k, ν (V k)) ≠ ∞ := ne_top_of_le_ne_top h (tsum_le_tsum hb)
  change ν (⋂ N : ℕ, ⋃ k ≥ N, U k) ≤ 0
  apply le_of_eq
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [ae_eventually_notMem hsum] with x hx
  intro hx'
  obtain ⟨N, hN⟩ := eventually_atTop.mp hx
  obtain ⟨k, hk, hu⟩ := mem_iUnion₂.mp (mem_iInter.mp hx' (max i N))
  apply hN k ((le_max_right i N).trans hk)
  rwa [show V k = U k from ite_eq_left ((le_max_left i N).trans hk)]

/-- Geometrically small open contents force a Hausdorff-null limsup. -/
theorem hausdorff_tail_null (hn : 0 < n) (U : ℕ → Set X)
    (h : ∀ k : ℕ, openContent X hn (k : ℝ≥0∞)⁻¹ (U k) ≤ (1 / 2 : ℝ≥0∞) ^ k) :
    (μH[(n : ℝ)] : Measure X) (⋂ N : ℕ, ⋃ k ≥ N, U k) = 0 := by
  apply hausdorff_tail_null_of_tsum hn U
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum h)
  simp only [div_eq_mul_inv, one_mul, ENNReal.tsum_geometric_two]
  exact ENNReal.ofNat_ne_top

end LedrappierYoung
