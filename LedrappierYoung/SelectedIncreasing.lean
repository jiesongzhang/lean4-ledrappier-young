import LedrappierYoung.SelectLabel
import Mathlib.MeasureTheory.Function.FactorsThrough

/-!
# Choosing increasing labels by an invariant index

The next observation reveals the index. For that coordinate, measurable
factorization recovers the current label from its successor. All other
coordinates have a fixed default value.
-/

open MeasureTheory InvariantGraphs

namespace LedrappierYoung

theorem select_increasing_label {X : Type} [MeasurableSpace X] [Nonempty X]
    (L : ℕ → Label X) {f : X → ℕ} (hf : Measurable f) {T : X ≃ᵐ X}
    (hi : ∀ x, f (T x) = f x)
    (hL : ∀ i, (L i).alg ≤ MeasurableSpace.comap T (L i).alg) :
    ∃ Q : Label X, Q.alg ≤ MeasurableSpace.comap T Q.alg ∧
      ∀ x y, Q.l x = Q.l y ↔ f x = f y ∧ (L (f x)).l x = (L (f x)).l y := by
  let z : X := Classical.arbitrary X
  let g (x : X) (i : ℕ) := if f x = i then (L i).l x else (L i).l z
  have hg : Measurable g := Measurable.of_eval fun i =>
    Measurable.ite (measurableSet_eq_fun hf measurable_const) (L i).meas measurable_const
  let p (x : X) := (f x, g x)
  refine ⟨⟨ℕ × (∀ i, (L i).Y), inferInstance, inferInstance, p, hf.prodMk hg⟩, ?_, ?_⟩
  · have hfac (i : ℕ) : ∃ d : (L i).Y → (L i).Y, Measurable d ∧
        (L i).l = d ∘ ((L i).l ∘ T) := by
      let : Nonempty (L i).Y := ⟨(L i).l z⟩
      have hh : Measurable[MeasurableSpace.comap T (L i).alg] (L i).l :=
        measurable_iff_comap_le.mpr (hL i)
      unfold Label.alg at hh
      rw [MeasurableSpace.comap_comp] at hh
      exact hh.exists_eq_measurable_comp
    choose d hd he using hfac
    let tail (u : ℕ × (∀ i, (L i).Y)) (i : ℕ) :=
      if u.1 = i then d i (u.2 i) else (L i).l z
    have ht : Measurable tail := Measurable.of_eval fun i =>
      Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
        ((hd i).comp ((measurable_pi_apply i).comp measurable_snd)) measurable_const
    let R (u : ℕ × (∀ i, (L i).Y)) := (u.1, tail u)
    have hm : Measurable R := measurable_fst.prodMk ht
    have hr (x : X) : R (p (T x)) = p x := by
      refine Prod.ext (hi x) ?_
      change tail (p (T x)) = g x
      funext i
      by_cases hx : f x = i
      · simpa [tail, p, g, hi, hx] using (congrFun (he i) x).symm
      · simp [tail, p, g, hi, hx]
    rintro _ ⟨S, hS, rfl⟩
    refine ⟨p ⁻¹' (R ⁻¹' S), ⟨_, hm hS, rfl⟩, ?_⟩
    ext x
    change R (p (T x)) ∈ S ↔ p x ∈ S
    rw [hr]
  · intro x y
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
