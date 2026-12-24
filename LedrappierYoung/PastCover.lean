import LedrappierYoung.FastPartition
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Closed sets of continuity for measurable labels

A countable family of compact sets inside any prescribed conull Borel set
suffices to recover almost every point. The label is continuous on each set.
For an invertible measure-preserving map, the prescribed set can first be
made exactly invariant by removing the orbits that ever leave it.
-/

open MeasureTheory Filter Set TopologicalSpace
open scoped ENNReal

namespace LedrappierYoung

/-- Lusin's theorem inside a prescribed measurable set. Approximate the
preimages of a countable basis by open supersets. Outside the union of the
errors all these preimages are relatively open at once. -/
private theorem closed_continuity_set {X Y : Type} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [MetricSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → Y} (hf : Measurable f) {E : Set X} (he : MeasurableSet E)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ K : Set X, IsClosed K ∧ K ⊆ E ∧ ContinuousOn f K ∧ μ (E \ K) ≤ ε := by
  let B := ↥(countableBasis Y)
  let : Countable B := (countable_countableBasis Y).to_subtype
  have hm (i : B) : MeasurableSet (f ⁻¹' i.val) :=
    hf (isOpen_of_mem_countableBasis i.property).measurableSet
  have hh := (ENNReal.half_pos hε).ne'
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hh B
  choose O hsub hopen _ hsmall using fun i => (hm i).exists_isOpen_sdiff_lt
    (measure_ne_top μ _) (hδ i).ne'
  let D := ⋃ i : B, O i \ f ⁻¹' i.val
  have hD : MeasurableSet D :=
    MeasurableSet.iUnion fun i => (hopen i).measurableSet.diff (hm i)
  have hbad : μ D ≤ ε / 2 :=
    (measure_iUnion_le _).trans ((tsum_le_tsum fun i => (hsmall i).le).trans hsum.le)
  obtain ⟨K, hK, hc, hd⟩ := (he.diff hD).exists_isClosed_sdiff_lt (measure_ne_top μ _) hh
  refine ⟨K, hc, hK.trans sdiff_subset, ?_, ?_⟩
  · apply (isBasis_countableBasis Y).continuousOn_iff.mpr
    intro s hs
    let i : B := ⟨s, hs⟩
    refine ⟨O i, hopen i, ?_⟩
    ext x
    exact ⟨fun hx => ⟨hsub i hx.1, hx.2⟩, fun hx =>
      ⟨Classical.byContradiction fun h => (hK hx.2).2 (mem_iUnion.mpr ⟨i, hx.1, h⟩), hx.2⟩⟩
  · have hcov : E \ K ⊆ D ∪ ((E \ D) \ K) := by
      intro x hx
      exact or_iff_not_imp_left.mpr fun h => ⟨⟨hx.1, h⟩, hx.2⟩
    exact (measure_mono hcov).trans ((measure_union_le _ _).trans
      ((add_le_add hbad hd.le).trans_eq (ENNReal.add_halves ε)))

/-- A measurable label is continuous on each member of a countable family
of closed subsets of `E` covering almost every point. -/
theorem compact_cover {X Y : Type} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [MetricSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → Y} (hf : Measurable f) {E : Set X} (he : MeasurableSet E)
    (hfull : ∀ᵐ x ∂μ, x ∈ E) :
    ∃ K : ℕ → Set X, (∀ n, IsClosed (K n) ∧ K n ⊆ E ∧ ContinuousOn f (K n)) ∧
      ∀ᵐ x ∂μ, ∃ n, x ∈ K n := by
  choose K hc hs hfK hm using fun n : ℕ => closed_continuity_set (μ := μ) hf he
    (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top n))
  refine ⟨K, fun n => ⟨hc n, hs n, hfK n⟩, ?_⟩
  have hz : μ (E \ ⋃ n, K n) = 0 := by
    apply nonpos_iff_eq_zero.mp
    apply ge_of_tendsto ENNReal.tendsto_inv_nat_nhds_zero
    exact Eventually.of_forall fun n =>
      (measure_mono (sdiff_subset_sdiff_right (subset_iUnion K n))).trans (hm n)
  filter_upwards [hfull, measure_eq_zero_iff_ae_notMem.mp hz] with x hx hn
  exact mem_iUnion.mp (Classical.byContradiction fun h => hn ⟨hx, h⟩)

/-- The points whose entire two-sided orbit lies in a conull measurable
set form a conull measurable subset invariant in both directions. -/
theorem invariant_core {X : Type} [MeasurableSpace X] {μ : Measure X} {T : X ≃ X}
    (ht : MeasurePreserving T μ μ) (hi : MeasurePreserving T.symm μ μ)
    {U : Set X} (hu : MeasurableSet U) (hfull : ∀ᵐ x ∂μ, x ∈ U) :
    ∃ E : Set X, MeasurableSet E ∧ (∀ᵐ x ∂μ, x ∈ E) ∧ E ⊆ U ∧
      ∀ x, T x ∈ E ↔ x ∈ E := by
  let E := ⋂ n : ℕ, (T^[n] ⁻¹' U) ∩ (T.symm^[n] ⁻¹' U)
  refine ⟨E, MeasurableSet.iInter fun n =>
    ((ht.iterate n).measurable hu).inter ((hi.iterate n).measurable hu), ?_, ?_, ?_⟩
  · simp only [E, mem_iInter, mem_inter_iff, mem_preimage]
    exact ae_all_iff.mpr fun n => ((ht.iterate n).quasiMeasurePreserving.ae hfull).and
      ((hi.iterate n).quasiMeasurePreserving.ae hfull)
  · exact fun _ hx => (mem_iInter.mp hx 0).1
  · intro x
    simp only [E, mem_iInter, mem_inter_iff, mem_preimage]
    constructor
    · intro h n
      refine ⟨?_, by simpa only [Function.iterate_succ_apply, T.symm_apply_apply] using
        (h (n+1)).2⟩
      cases n with
      | zero => simpa using (h 1).2
      | succ n => exact (h n).1
    · intro h n
      refine ⟨(h (n+1)).1, ?_⟩
      cases n with
      | zero => exact (h 1).1
      | succ n => simp only [Function.iterate_succ_apply, T.symm_apply_apply]; exact (h n).2

end LedrappierYoung
