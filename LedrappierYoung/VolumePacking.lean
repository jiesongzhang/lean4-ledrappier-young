import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Choose

/-!
# Packing a cover by nested cylinders

For each point, the first level of any good cylinder covering that
point selects a maximal cylinder. Distinct maximal cylinders are
disjoint and have positive mass, so only countably many are needed.
The representatives and the covered set need not be measurable.
-/

open MeasureTheory Set
open scoped ENNReal

namespace LedrappierYoung

variable {X : Type} [MeasurableSpace X]

/-- Comparing cylinder masses with disjoint pieces of a reference
measure gives a bound on the outer probability of the covered set. -/
theorem volume_packing {P V : Measure X} [IsProbabilityMeasure P] {K : ℝ≥0∞}
    {B U : Set X} {a D : ℕ → X → Set X} {good : ℕ → X → Prop}
    (ha : ∀ n y, MeasurableSet (a n y)) (hmem : ∀ n y, y ∈ a n y)
    (htree : ∀ n m y z, n ≤ m → z ∉ a n y → Disjoint (a n y) (a m z))
    (hcover : ∀ y ∈ B, ∃ n, good n y)
    (hgood : ∀ n y, y ∈ B → good n y →
      0 < P (a n y) ∧ P (a n y) ≤ K * V (D n y) ∧ MeasurableSet (D n y) ∧ D n y ⊆ U)
    (hD : ∀ n m y z, y ∈ B → good n y → z ∈ B → good m z →
      n ≤ m → z ∉ a n y → Disjoint (D n y) (D m z)) :
    P B ≤ K * V U := by
  classical
  let S := {s : Set X | ∃ n y, y ∈ B ∧ good n y ∧ a n y = s ∧
    ∀ m z, z ∈ B → good m z → y ∈ a m z → n ≤ m}
  have hsym (n : ℕ) (y z : X) (hz : z ∈ a n y) : y ∈ a n z := by
    by_contra h
    exact disjoint_left.mp (htree n n z y le_rfl h) (hmem n z) hz
  have hnest (n m : ℕ) (y z : X) (hn : n ≤ m) (hz : z ∈ a n y) : a m z ⊆ a n y := by
    intro u hu
    by_contra h
    exact disjoint_left.mp (htree n m y u hn h) hz (hsym m z u hu)
  have hfull : B ⊆ ⋃ i : S, i.val := by
    intro x hx
    have hex : ∃ n, ∃ y ∈ B, good n y ∧ x ∈ a n y := by
      obtain ⟨n, hn⟩ := hcover x hx
      exact ⟨n, x, hx, hn, hmem n x⟩
    obtain ⟨y, hy, hg, hxy⟩ := Nat.find_spec hex
    have hmax : a (Nat.find hex) y ∈ S := by
      refine ⟨Nat.find hex, y, hy, hg, rfl, ?_⟩
      intro m z hz hg' hyz
      rcases le_total (Nat.find hex) m with h | h
      · exact h
      · exact Nat.find_min' hex ⟨z, hz, hg', hnest m _ z y h hyz hxy⟩
    exact mem_iUnion.mpr ⟨⟨_, hmax⟩, hxy⟩
  have hrep (i : S) : ∃ n y, y ∈ B ∧ good n y ∧ a n y = i.val ∧
      ∀ m z, z ∈ B → good m z → y ∈ a m z → n ≤ m := i.property
  choose n y hB hg he hmin using hrep
  let F (i : S) := D (n i) (y i)
  have hsep (i j : S) (hne : i ≠ j) (hn : n i ≤ n j) : y j ∉ a (n i) (y i) := by
    intro hy
    have hij := le_antisymm hn (hmin j (n i) (y i) (hB i) (hg i) hy)
    apply hne
    apply Subtype.ext
    rw [← he i, ← he j, ← hij]
    exact Subset.antisymm (hnest _ _ _ _ le_rfl (hsym _ _ _ hy)) (hnest _ _ _ _ le_rfl hy)
  have hpair (i j : S) (hne : i ≠ j) (hn : n i ≤ n j) :
      Disjoint i.val j.val ∧ Disjoint (F i) (F j) := by
    have h := hsep i j hne hn
    rw [← he i, ← he j]
    exact ⟨htree _ _ _ _ hn h, hD _ _ _ _ (hB i) (hg i) (hB j) (hg j) hn h⟩
  have hd (i j : S) (hne : i ≠ j) : Disjoint i.val j.val ∧ Disjoint (F i) (F j) := by
    rcases le_total (n i) (n j) with hn | hn
    · exact hpair i j hne hn
    · obtain ⟨h₁, h₂⟩ := hpair j i (Ne.symm hne) hn
      exact ⟨h₁.symm, h₂.symm⟩
  have hpiece (i : S) : MeasurableSet i.val ∧ 0 < P i.val ∧
      P i.val ≤ K * V (F i) ∧ MeasurableSet (F i) ∧ F i ⊆ U := by
    rw [← he i]
    exact ⟨ha _ _, hgood _ _ (hB i) (hg i)⟩
  have hc := Measure.countable_meas_pos_of_disjoint_iUnion (μ := P) (As := fun i : S => i.val)
    (fun i => (hpiece i).1) (fun i j h => (hd i j h).1)
  let : Countable S := countable_univ_iff.mp (hc.mono fun i _ => (hpiece i).2.1)
  calc
    P B ≤ ∑' i : S, P i.val := (measure_mono hfull).trans (measure_iUnion_le _)
    _ ≤ ∑' i : S, K * V (F i) := tsum_le_tsum fun i => (hpiece i).2.2.1
    _ = K * V (⋃ i, F i) := by
      rw [ENNReal.tsum_mul_left, measure_iUnion (f := F) (fun i j h => (hd i j h).2)
        (fun i => (hpiece i).2.2.2.1)]
    _ ≤ K * V U := mul_le_mul_right (measure_mono (iUnion_subset fun i =>
      (hpiece i).2.2.2.2)) K

end LedrappierYoung
