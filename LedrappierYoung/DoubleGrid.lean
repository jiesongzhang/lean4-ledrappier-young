import LedrappierYoung.MovingGrid
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Nat.Pairing

/-!
# A common shift for a doubly indexed family of grids

Exponential widths at the combined time factor into two summable sequences.
Enumerating the pairs thus preserves summability.
-/

open MeasureTheory Filter

namespace LedrappierYoung.Recurrent

theorem double_grid_cut {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {m : ℕ} {g : ℕ → ℕ → X → Fin m → ℝ} (hg : ∀ k n, Measurable (g k n))
    {r : ℝ} (hr : 0 < r) :
    ∃ t : ℝ, ∀ᵐ x ∂μ, ∃ C : ℝ, 0 < C ∧ ∀ k n : ℕ, ∀ j : Fin m, ∀ y : ℝ,
      |y - g k n x j| < C * scale (-r) (k + n) → ⌊g k n x j - t⌋ = ⌊y - t⌋ := by
  have hs : Summable (scale (-r)) := by
    unfold scale
    simpa only [Real.exp_nat_mul] using summable_geometric_of_lt_one
      (Real.exp_pos (-r)).le (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hr))
  let w (p : ℕ × ℕ) := scale (-r) (p.1 + p.2)
  have hw : Summable w := by
    have hp : 0 ≤ scale (-r) := fun n => (scale_pos _ n).le
    simpa only [w, scale, Nat.cast_add, add_mul, Real.exp_add] using hs.mul_of_nonneg hs hp hp
  let e := Nat.pairEquiv.symm
  have hle (p : ℕ × ℕ) : w p ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos
      (Nat.cast_nonneg (p.1 + p.2)) (neg_nonpos.mpr hr.le))
  obtain ⟨t, ht⟩ := grid_cut_of_summable (μ := μ) (g := fun i => g (e i).1 (e i).2)
    (w := w ∘ e) (fun i => hg (e i).1 (e i).2) (fun i => scale_pos (-r) ((e i).1 + (e i).2))
    (fun i => hle (e i)) (e.summable_iff.mpr hw)
  refine ⟨t, ?_⟩
  filter_upwards [ht] with x hx
  obtain ⟨C, hC, h⟩ := hx
  refine ⟨C, hC, fun k n j y => ?_⟩
  simpa only [Function.comp_apply, e.apply_symm_apply, w] using h (e.symm (k, n)) j y

end LedrappierYoung.Recurrent
