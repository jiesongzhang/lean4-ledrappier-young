import LedrappierYoung.ExponentialGrid

/-!
# Choosing one of countably many measurable partitions

The chosen index is part of the observation. At points assigned the
same index the partition only tests the label for that index.
-/

open MeasureTheory InvariantGraphs

namespace LedrappierYoung

theorem select_label {X : Type} [MeasurableSpace X] [Nonempty X]
    (L : ℕ → Label X) {f : X → ℕ} (hf : Measurable f) :
    ∃ Q : Label X, ∀ x y, Q.l x = Q.l y ↔ f x = f y ∧ (L (f x)).l x = (L (f x)).l y := by
  let z : X := Classical.arbitrary X
  let g (x : X) (i : ℕ) := if f x = i then (L i).l x else (L i).l z
  have hg : Measurable g := Measurable.of_eval fun i =>
    Measurable.ite (measurableSet_eq_fun hf measurable_const) (L i).meas measurable_const
  refine ⟨⟨ℕ × (∀ i, (L i).Y), inferInstance, inferInstance, fun x => (f x, g x),
    hf.prodMk hg⟩, fun x y => ?_⟩
  change (f x, g x) = (f y, g y) ↔ _
  rw [Prod.mk.injEq]
  refine and_congr_right fun h => ?_
  constructor
  · intro e
    simpa [g, ← h] using congrFun e (f x)
  · intro e
    funext i
    by_cases he : f x = i
    · subst i
      simpa [g, ← h] using e
    · simp [g, ← h, he]

end LedrappierYoung
