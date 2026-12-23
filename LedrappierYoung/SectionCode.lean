import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Measurable codes for closed sections

A bit records whether the section meets the closure of a basis element.
The event is closed by compactness of the second factor. Regularity lets
these bits separate distinct closed sections, including the empty section.
The parameter space need not be compact.
-/

open Set TopologicalSpace

namespace LedrappierYoung

/-- A closed relation with compact metrizable target admits a measurable
label whose fibers are exactly the classes of equality of sections. -/
theorem exists_section_code {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace Y] [CompactSpace Y] [RegularSpace Y]
    [SecondCountableTopology Y] {R : Set (X × Y)} (hR : IsClosed R) :
    ∃ c : X → ℕ → Bool, Measurable c ∧
      ∀ x y, c x = c y ↔ {z | (x, z) ∈ R} = {z | (y, z) ∈ R} := by
  classical
  obtain ⟨B, hB, _, hb⟩ := exists_countable_basis Y
  obtain ⟨U, hU⟩ := (hB.insert ∅).exists_eq_range ⟨∅, mem_insert _ _⟩
  let S (x : X) := {z | (x, z) ∈ R}
  have hS (x : X) : IsClosed (S x) := hR.preimage (continuous_const.prodMk continuous_id)
  let E (n : ℕ) := {x | (S x ∩ closure (U n)).Nonempty}
  have hE (n : ℕ) : IsClosed (E n) := by
    have eq : E n = Prod.fst '' (R ∩ Prod.snd ⁻¹' closure (U n)) := by
      ext x
      constructor
      · rintro ⟨z, hz, hu⟩
        exact ⟨(x, z), ⟨hz, hu⟩, rfl⟩
      · rintro ⟨⟨x, z⟩, ⟨hz, hu⟩, rfl⟩
        exact ⟨z, hz, hu⟩
    rw [eq]
    exact isClosedMap_fst_of_compactSpace _ (hR.inter (isClosed_closure.preimage continuous_snd))
  let c (x : X) (n : ℕ) := if x ∈ E n then true else false
  have hbit (x : X) (n : ℕ) : c x n = true ↔ x ∈ E n := by simp [c]
  have hsub (x y : X) (he : c x = c y) : S x ⊆ S y := by
    intro z hz
    by_contra hn
    obtain ⟨K, hK, hclosed, hle⟩ :=
      exists_mem_nhds_isClosed_subset ((hS y).isOpen_compl.mem_nhds hn)
    obtain ⟨V, hV, hzV, hVK⟩ := hb.mem_nhds_iff.mp hK
    have hv : V ∈ range U := hU ▸ mem_insert_of_mem ∅ hV
    obtain ⟨n, rfl⟩ := hv
    have hx : c x n = true := (hbit x n).mpr ⟨z, hz, subset_closure hzV⟩
    rw [he] at hx
    obtain ⟨w, hw, hw'⟩ := (hbit y n).mp hx
    exact hle (closure_minimal hVK hclosed hw') hw
  refine ⟨c, measurable_pi_iff.mpr (fun n => Measurable.ite (hE n).measurableSet
    measurable_const measurable_const), fun x y => ⟨fun h => (hsub x y h).antisymm
      (hsub y x h.symm), ?_⟩⟩
  intro h
  change S x = S y at h
  funext n
  simp only [c, E, mem_ofPred_eq, h]

end LedrappierYoung
