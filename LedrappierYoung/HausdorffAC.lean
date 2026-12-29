import LedrappierYoung.OpenTests
import LedrappierYoung.OpenContentNull
import LedrappierYoung.ContentTail

/-!
# A measurable absolute continuity test for Hausdorff measure

The reference measure need not be σ-finite. For every mass tolerance
one scale and one content tolerance suffice on all open sets. Otherwise
a sequence of open sets yields a limsup of zero Hausdorff measure and
positive probability.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace LedrappierYoung

variable {X Y : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] {n : ℕ} {ν : Measure X} [IsFiniteMeasure ν]

theorem ac_hausdorff_iff (hn : 0 < n) :
    ν ≪ (μH[(n : ℝ)] : Measure X) ↔
      ∀ l : ℕ, ∃ k : ℕ, ∀ s ∈ {s : Set X | IsOpen s ∧
        openContent X hn (k : ℝ≥0∞)⁻¹ s < (1/2 : ℝ≥0∞)^k}, ν s ≤ (l : ℝ≥0∞)⁻¹ := by
  constructor
  · intro ha l
    by_contra! h
    choose U hU hν using h
    have hz : ν (⋂ N : ℕ, ⋃ k ≥ N, U k) = 0 :=
      ha (hausdorff_tail_null hn U (fun k => (hU k).2.le))
    let D (N : ℕ) := ⋃ k ≥ N, U k
    have hd : Antitone D := fun i j hij x hx => by
      obtain ⟨k, hk, hu⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨k, hij.trans hk, hu⟩
    have hm (N : ℕ) : IsOpen (D N) := isOpen_iUnion fun k => isOpen_iUnion fun _ => (hU k).1
    have ht := tendsto_measure_iInter_atTop (μ := ν)
      (fun N => (hm N).measurableSet.nullMeasurableSet) hd ⟨0, measure_ne_top _ _⟩
    change ν (⋂ N, D N) = 0 at hz
    rw [hz] at ht
    have hp : (0 : ℝ≥0∞) < (l : ℝ≥0∞)⁻¹ := by simp
    obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds hp)).exists
    have hs : U k ⊆ D k := subset_iUnion₂_of_subset k le_rfl Subset.rfl
    exact (hν k).not_ge ((measure_mono hs).trans hk.le)
  · intro h s hs
    apply nonpos_iff_eq_zero.mp
    apply ge_of_tendsto ENNReal.tendsto_inv_nat_nhds_zero
    filter_upwards with l
    obtain ⟨k, hk⟩ := h l
    obtain ⟨U, hu, hsub, hsmall⟩ := exists_open_content hn hs
      (show (0 : ℝ≥0∞) < (k : ℝ≥0∞)⁻¹ by simp)
      (show (0 : ℝ≥0∞) < (1/2 : ℝ≥0∞)^k from pos_iff_ne_zero.mpr
        (pow_ne_zero k (by simp [div_eq_mul_inv])))
    exact (measure_mono hsub).trans (hk U ⟨hu, hsmall⟩)

theorem measurableSet_ac_hausdorff [SecondCountableTopology X]
    {v : Y → Measure X} [∀ y, IsFiniteMeasure (v y)] (hv : Measurable v) (hn : 0 < n) :
    MeasurableSet {y | v y ≪ (μH[(n : ℝ)] : Measure X)} := by
  simp_rw [ac_hausdorff_iff hn]
  rw [ofPred_forall]
  refine MeasurableSet.iInter fun l => ?_
  rw [ofPred_exists]
  refine MeasurableSet.iUnion fun k => ?_
  refine measurableSet_forall_open hv (A := {s : Set X | IsOpen s ∧
    openContent X hn (k : ℝ≥0∞)⁻¹ s < (1/2 : ℝ≥0∞)^k}) ?_ _
  exact fun _ h => h.1

end LedrappierYoung
