import LedrappierYoung.LabelStep

/-!
# Coding countably many symbols with bounded branching

The current symbol determines a finite list of possible successors.
If the lengths of these lists are uniformly bounded, the index in a
local list can be recorded in a common finite alphabet.
-/

namespace LedrappierYoung

variable {X I : Type}

/-- The number of possible next symbols is uniformly bounded over all
current symbols, including those in a countably infinite alphabet. -/
def BoundedBranches (T : X ≃ X) (a : X → I) : Prop :=
  ∃ N : ℕ, ∀ i : I, ∃ S : Finset I, S.card ≤ N ∧ ∀ x, a x = i → a (T x) ∈ S

namespace BoundedBranches

/-- The full alphabet bounds every successor list in the finite case. -/
theorem of_finite [Fintype I] (T : X ≃ X) (a : X → I) : BoundedBranches T a :=
  ⟨Fintype.card I, fun _ => ⟨Finset.univ, le_rfl, fun _ _ => Finset.mem_univ _⟩⟩

/-- A countable collection of levels with a finite tag at each level.
Jumps of at most `d` levels allow at most `(2*d + 1) * card I` successors. -/
theorem of_level_jumps [Finite I] {T : X ≃ X} {a : X → ℕ × I} {d : ℕ}
    (h : ∀ x, (a x).1 ≤ (a (T x)).1 + d ∧ (a (T x)).1 ≤ (a x).1 + d) :
    BoundedBranches T a := by
  let _ := Fintype.ofFinite I
  refine ⟨(2 * d + 1) * Fintype.card I, fun i =>
    ⟨Finset.Icc (i.1 - d) (i.1 + d) ×ˢ Finset.univ, ?_, ?_⟩⟩
  · rw [Finset.card_product, Nat.card_Icc, Finset.card_univ]
    exact Nat.mul_le_mul_right _ (by omega)
  · intro x hx
    rw [← hx, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨Nat.sub_le_iff_le_add.mpr (h x).1, (h x).2⟩, Finset.mem_univ _⟩

variable [MeasurableSpace X] [MeasurableSpace I] [StandardBorelSpace I] [Countable I]
    {T : X ≃ X} {a : X → I}

/-- Enumerate the successors separately for each current symbol. The
encoding is measurable because the set of allowed pairs is countable. -/
theorem code (h : BoundedBranches T a) (ht : Measurable T) (ha : Measurable a) :
    ∃ P : Block X, ∀ x y, a x = a y → (P.read x = P.read y ↔ a (T x) = a (T y)) := by
  obtain ⟨N, hN⟩ := h
  choose S hs hmem using hN
  let V := {p : I × I // p.2 ∈ S p.1}
  let pair (x : X) : V := ⟨(a x, a (T x)), hmem (a x) x rfl⟩
  have hp : Measurable pair := (ha.prodMk (ha.comp ht)).subtype_mk
  let enc (v : V) : Fin N :=
    Fin.castLE (hs v.val.1) ((S v.val.1).equivFin ⟨v.val.2, v.property⟩)
  have he (v w : V) (hvw : v.val.1 = w.val.1) :
      enc v = enc w ↔ v.val.2 = w.val.2 := by
    rcases v with ⟨⟨i, j⟩, hj⟩
    rcases w with ⟨⟨k, l⟩, hl⟩
    change i = k at hvw
    subst k
    exact (Fin.castLE_injective (hs i)).eq_iff.trans
      ((S i).equivFin.injective.eq_iff.trans Subtype.ext_iff)
  exact ⟨⟨Fin N, inferInstance, inferInstance, inferInstance, enc ∘ pair,
    (measurable_of_countable enc).comp hp⟩, fun x y => he (pair x) (pair y)⟩

end BoundedBranches
end LedrappierYoung
