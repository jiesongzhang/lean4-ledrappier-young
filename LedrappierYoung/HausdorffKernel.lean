import LedrappierYoung.HausdorffSection
import Mathlib.Data.Nat.Pairing
import Mathlib.Probability.Kernel.Defs

/-!
# Hausdorff measure kernels on unions of closed sections

The ambient measure need not be σ-finite. We first cut each closed
relation by an upper bound on its section mass. Closed tests extend to
Borel tests on each cut because the section measures there are finite.
Disjointifying all cuts gives a countable sum of uniformly finite kernels.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace LedrappierYoung

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [CompactSpace X] [BorelSpace X]
    {H μ : Measure X}

private theorem measurable_section_of_closed_tests {v : X → Measure X}
    (hfin : ∀ x, v x univ ≠ ∞)
    (hc : ∀ B : Set (X × X), IsClosed B → Measurable (fun x => v x (Prod.mk x ⁻¹' B)))
    {B : Set (X × X)} (hB : MeasurableSet B) :
    Measurable (fun x => v x (Prod.mk x ⁻¹' B)) := by
  have hgen : (inferInstance : MeasurableSpace (X × X)) =
      MeasurableSpace.generateFrom {s : Set (X × X) | IsClosed s} := by
    rw [BorelSpace.measurable_eq (X := X × X), borel_eq_generateFrom_isClosed]
  induction B, hB using MeasurableSpace.induction_on_inter hgen isPiSystem_isClosed with
  | empty => exact hc _ isClosed_empty
  | basic B hB => exact hc B hB
  | compl B hB ih =>
    have he (x : X) : v x (Prod.mk x ⁻¹' Bᶜ) = v x univ - v x (Prod.mk x ⁻¹' B) := by
      rw [preimage_compl]
      exact measure_compl (measurable_prodMk_left hB)
        (ne_top_of_le_ne_top (hfin x) (measure_mono (subset_univ _)))
    have hu : Measurable (fun x => v x univ) := by
      simpa only [preimage_univ] using hc _ isClosed_univ
    simp_rw [he]
    exact hu.sub ih
  | iUnion f hd hm ih =>
    have he (x : X) : v x (Prod.mk x ⁻¹' ⋃ i, f i) = ∑' i, v x (Prod.mk x ⁻¹' f i) := by
      rw [preimage_iUnion, measure_iUnion]
      · exact hd.mono fun _ _ => .preimage _
      · exact fun i => measurable_prodMk_left (hm i)
    simp_rw [he]
    exact Measurable.tsum ih

/-- On any Borel subset of a bounded cut, the restricted section
measures form a finite kernel. -/
private theorem finite_kernel_on_cut
    (hm : ∀ B : Set (X × X), IsClosed B → Measurable (fun x => H (Prod.mk x ⁻¹' B)))
    {F : Set (X × X)} (hF : IsClosed F) (m : ℕ)
    {S : Set (X × X)} (hS : MeasurableSet S)
    (hsub : S ⊆ F ∩ Prod.fst ⁻¹' {x | H (Prod.mk x ⁻¹' F) ≤ m}) :
    ∃ κ : Kernel X X, IsFiniteKernel κ ∧ ∀ x, κ x = H.restrict (Prod.mk x ⁻¹' S) := by
  classical
  let C := {x | H (Prod.mk x ⁻¹' F) ≤ m}
  let Q := F ∩ Prod.fst ⁻¹' C
  let v (x : X) := H.restrict (Prod.mk x ⁻¹' Q)
  have hC : MeasurableSet C := measurableSet_le (hm F hF) measurable_const
  have hQ (x : X) : Prod.mk x ⁻¹' Q = if x ∈ C then Prod.mk x ⁻¹' F else ∅ := by
    ext y
    by_cases hx : x ∈ C <;> simp [Q, hx]
  have hb (x : X) : v x univ ≤ m := by
    unfold v
    rw [Measure.restrict_apply_univ, hQ]
    split_ifs with hx
    · exact hx
    · simp
  have hf (x : X) : v x univ ≠ ∞ := ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (hb x)
  have hc (B : Set (X × X)) (hB : IsClosed B) :
      Measurable (fun x => v x (Prod.mk x ⁻¹' B)) := by
    have he (x : X) : v x (Prod.mk x ⁻¹' B) =
        if x ∈ C then H (Prod.mk x ⁻¹' (B ∩ F)) else 0 := by
      unfold v
      rw [Measure.restrict_apply (measurable_prodMk_left hB.measurableSet), hQ, preimage_inter]
      split_ifs <;> simp
    simp_rw [he]
    exact Measurable.ite hC (hm _ (hB.inter hF)) measurable_const
  have hk : Measurable (fun x => H.restrict (Prod.mk x ⁻¹' S)) := by
    refine Measure.measurable_of_measurable_coe _ fun t ht => ?_
    have htS : MeasurableSet ((Prod.snd : X × X → X) ⁻¹' t ∩ S) :=
      (measurable_snd ht).inter hS
    have hle : (Prod.snd : X × X → X) ⁻¹' t ∩ S ⊆ Q := inter_subset_right.trans hsub
    have he (x : X) : v x (Prod.mk x ⁻¹' (Prod.snd ⁻¹' t ∩ S)) =
        H.restrict (Prod.mk x ⁻¹' S) t := by
      unfold v
      rw [Measure.restrict_apply (measurable_prodMk_left htS), ← preimage_inter,
        inter_eq_left.mpr hle, Measure.restrict_apply ht, preimage_inter,
        show Prod.mk x ⁻¹' (Prod.snd ⁻¹' t) = t by rfl]
    simpa only [he] using measurable_section_of_closed_tests hf hc htS
  refine ⟨⟨_, hk⟩, ⟨⟨m, ENNReal.natCast_lt_top _, fun x => ?_⟩⟩, fun _ => rfl⟩
  exact (Measure.restrict_mono_set H (preimage_mono hsub) univ).trans (hb x)

/-- Measurability on closed sections suffices for an s-finite kernel
on their union, provided each section is finite at almost every centre. -/
theorem exists_kernel_of_closed_sections
    (hm : ∀ B : Set (X × X), IsClosed B → Measurable (fun x => H (Prod.mk x ⁻¹' B)))
    {F : ℕ → Set (X × X)} (hF : ∀ j, IsClosed (F j))
    (hh : ∀ᵐ x ∂μ, ∀ j, H (Prod.mk x ⁻¹' F j) ≠ ∞) :
    ∃ κ : Kernel X X, IsSFiniteKernel κ ∧ ∀ᵐ x ∂μ,
      κ x = H.restrict (Prod.mk x ⁻¹' ⋃ j, F j) := by
  let A (i : ℕ) := F i.unpair.1 ∩ Prod.fst ⁻¹' {x | H (Prod.mk x ⁻¹' F i.unpair.1) ≤ i.unpair.2}
  have hA (i : ℕ) : MeasurableSet (A i) :=
    (hF _).measurableSet.inter (measurable_fst (measurableSet_le (hm _ (hF _)) measurable_const))
  have hd := MeasurableSet.disjointed hA
  choose K hK he using fun i : ℕ => finite_kernel_on_cut hm (hF i.unpair.1) i.unpair.2
    (hd i) (disjointed_subset A i)
  refine ⟨Kernel.sum K, ⟨⟨K, hK, rfl⟩⟩, ?_⟩
  filter_upwards [hh] with x hx
  have hcover : Prod.mk x ⁻¹' (⋃ j, F j) = Prod.mk x ⁻¹' ⋃ i, A i := by
    ext y
    simp only [mem_preimage, mem_iUnion]
    constructor
    · rintro ⟨j, hj⟩
      obtain ⟨m, hmx⟩ := ENNReal.exists_nat_gt (hx j)
      refine ⟨Nat.pair j m, ?_⟩
      unfold A
      rw [Nat.unpair_pair]
      exact ⟨hj, hmx.le⟩
    · rintro ⟨i, hi⟩
      exact ⟨i.unpair.1, hi.1⟩
  rw [Kernel.sum_apply, hcover, ← iUnion_disjointed (f := A), preimage_iUnion]
  simp_rw [he]
  symm
  apply Measure.restrict_iUnion
  · exact (disjoint_disjointed A).mono fun _ _ => .preimage _
  · exact fun i => measurable_prodMk_left (hd i)

/-- The kernel of Hausdorff measures on a countable union of closed
sections. Overlaps are allowed and the union may have infinite mass. -/
theorem exists_hausdorff_kernel {F : ℕ → Set (X × X)} {n : ℕ}
    (hF : ∀ j, IsClosed (F j)) (hn : 0 < n)
    (hh : ∀ᵐ x ∂μ, ∀ j, (μH[(n : ℝ)] : Measure X) (Prod.mk x ⁻¹' F j) ≠ ∞) :
    ∃ κ : Kernel X X, IsSFiniteKernel κ ∧ ∀ᵐ x ∂μ,
      κ x = (μH[(n : ℝ)] : Measure X).restrict (Prod.mk x ⁻¹' ⋃ j, F j) :=
  exists_kernel_of_closed_sections (fun _ h => measurable_hausdorff_section h hn) hF hh

end LedrappierYoung
