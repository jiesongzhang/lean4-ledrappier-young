import LedrappierYoung.ChartCompare
import SmoothDynamics.PesinBlocks

/-!
# Backward contraction from a positive-measure block

At almost every centre, the first visit of the backward orbit to the block
gives a measurable prefactor. Compactness controls distances before that
visit. Afterwards the estimate on the block applies at the original rate.
-/

open MeasureTheory Metric Set
open SmoothDynamics.PesinBlocks

namespace LedrappierYoung

/-- A uniform backward estimate on a positive-measure set extends to almost
every centre. The prefactor works for all related points simultaneously,
without a measurability assumption on the relation. -/
theorem return_envelope {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ X} {R : X → X → Prop}
    (hi : Ergodic T.symm μ) (hback : ∀ x y, R x y → R (T.symm x) (T.symm y))
    {K : Set X} (hK : MeasurableSet K) (hk : 0 < μ K)
    {r C : ℝ} (hr : 0 < r) (hc : 0 < C)
    (h : ∀ x ∈ K, ∀ y, R x y → ∀ n : ℕ,
      dist (T.symm^[n] x) (T.symm^[n] y) ≤ C * scale (-r) n) :
    ∃ B : X → ℝ, Measurable B ∧ ∀ᵐ x ∂μ, ∀ y, R x y → ∀ n : ℕ,
      dist (T.symm^[n] x) (T.symm^[n] y) ≤ B x * scale (-r) n := by
  classical
  let V := ⋃ n : ℕ, T.symm^[n] ⁻¹' K
  have hV : MeasurableSet V := MeasurableSet.iUnion fun n => (hi.measurable.iterate n) hK
  let p (x : X) (n : ℕ) := x ∉ V ∨ T.symm^[n] x ∈ K
  have hp (x : X) : ∃ n, p x n := by
    by_cases hx : x ∈ V
    · obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      exact ⟨n, Or.inr hn⟩
    · exact ⟨0, Or.inl hx⟩
  let k (x : X) := Nat.find (hp x)
  have hm : Measurable k := measurable_find hp fun n =>
    hV.compl.union ((hi.measurable.iterate n) hK)
  let D := max C (diam (univ : Set X))
  refine ⟨fun x => D * scale r (k x), ((measurable_of_countable (scale r)).comp hm).const_mul D, ?_⟩
  filter_upwards [ae_frequent_visits hi hK hk] with x hx y hxy n
  have hxK : T.symm^[k x] x ∈ K :=
    (Nat.find_spec (hp x)).resolve_left (not_not.mpr (mem_iUnion.mpr hx.exists))
  rw [mul_assoc, scale, scale, ← Real.exp_add, mul_neg, ← sub_eq_add_neg, ← sub_mul]
  rcases le_total (k x) n with hn | hn
  · have hR (j : ℕ) : R (T.symm^[j] x) (T.symm^[j] y) := by
      induction j with
      | zero => exact hxy
      | succ j ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact hback _ _ ih
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have he : (k x : ℝ) - ↑(m + k x) = -(m : ℝ) := by rw [Nat.cast_add]; ring
    rw [Function.iterate_add_apply, Function.iterate_add_apply, he, neg_mul, ← mul_neg]
    exact (h _ hxK _ (hR (k x)) m).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (scale_pos _ _).le)
  · have hd : dist (T.symm^[n] x) (T.symm^[n] y) ≤ D :=
      (dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)).trans
        (le_max_right _ _)
    exact hd.trans (le_mul_of_one_le_right (hc.le.trans (le_max_left _ _))
      (Real.one_le_exp (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hn)) hr.le)))

end LedrappierYoung
