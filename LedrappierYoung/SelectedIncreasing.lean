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
  · change MeasurableSpace.comap p inferInstance ≤
      MeasurableSpace.comap T (MeasurableSpace.comap p inferInstance)
    rw [MeasurableSpace.comap_comp]
    let σ (_ : Unit) := MeasurableSpace.comap (p ∘ T) inferInstance
    have hn : Measurable[σ ()] (p ∘ T) := comap_measurable _
    have hf' : Measurable[σ ()] f := by
      have h : Measurable[σ ()] (fun x => f (T x)) := hn.fst
      rwa [show (fun x => f (T x)) = f from funext hi] at h
    apply Measurable.comap_le
    change Measurable[σ ()] (fun x => (f x, g x))
    refine hf'.prodMk (Measurable.of_eval (f := g) fun i => ?_)
    have : Nonempty (L i).Y := ⟨(L i).l z⟩
    have hh : Measurable[MeasurableSpace.comap T (L i).alg] (L i).l :=
      measurable_iff_comap_le.mpr (hL i)
    unfold Label.alg at hh
    rw [MeasurableSpace.comap_comp] at hh
    obtain ⟨d, hd, he⟩ := hh.exists_eq_measurable_comp
    have hgi : Measurable[σ ()] (fun x => g (T x) i) := hn.snd.eval (a := i)
    have heq : (fun x => g x i) =
        (fun x => if f x = i then d (g (T x) i) else (L i).l z) := by
      funext x
      by_cases hx : f x = i
      · simpa [g, hi, hx] using congrFun he x
      · simp [g, hx]
    rw [heq]
    exact Measurable.ite (measurableSet_eq_fun hf' measurable_const)
      (hd.comp hgi) measurable_const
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
