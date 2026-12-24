import LedrappierYoung.BackwardControl
import LedrappierYoung.Balance

/-!
# Comparing two transversals through a common past

The sections at time zero and time j need not have a regular transition
map. Compare both to the same ambient chord at time -k. Its distance is
bounded from above using the first section and from below using the second.
-/

open Filter

namespace LedrappierYoung

variable {X : Type} [MetricSpace X] {T : X ≃ X} {x y : X}
    {a b f C D E p r t : ℝ}

private theorem join_errors {u v w : ℝ} (hc : 1 ≤ C) (hu : 0 ≤ u) (hv : 0 ≤ v)
    : C * u * (C * (v + w) + w) ≤ C * (C+1) * u * (v + w) := by
  have := mul_nonneg (mul_nonneg (zero_le_one.trans hc) hu) hv
  linarith only [this]

/-- Two unrelated estimates on the original pair and its iterate suffice.
No bound is needed at intermediate times. -/
theorem BackwardControl.transport (h : BackwardControl T x y D a b f C)
    (hc : 1 ≤ C) (hf : 0 < f) {n j : ℕ} (k : ℕ)
    (h' : BackwardControl T (T^[j] x) (T^[j] y) E a b f C) (hd : D ≤ scale (-p) n) :
    E ≤ C * (C+1) * scale b (j+k) * (scale (-a) k * scale (-p) n + scale (-f) k) := by
  have hi : Function.LeftInverse T.symm T := T.symm_apply_apply
  have he (z : X) : T.symm^[j+k] (T^[j] z) = T.symm^[k] z := by
    rw [Nat.add_comm, Function.iterate_add_apply, hi.iterate j z]
  have hu := h'.lower (j+k)
  rw [he, he] at hu
  have hf' : scale (-f) (j+k) ≤ scale (-f) k := by
    rw [scale, scale, Real.exp_le_exp, Nat.cast_add]
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hf.le]
  have hz := zero_le_one.trans hc
  refine hu.trans (le_trans ?_ (join_errors hc (scale_pos _ _).le
    (mul_nonneg (scale_pos _ _).le (scale_pos _ _).le)))
  exact mul_le_mul_of_nonneg_left (add_le_add ((h.upper k).trans
    (mul_le_mul_of_nonneg_left (add_le_add_left
      (mul_le_mul_of_nonneg_left hd (scale_pos _ _).le) _) hz)) hf')
    (mul_nonneg hz (scale_pos _ _).le)

/-- For initially close points use the ambient estimate at time zero
and the transverse lower estimate at the same time. -/
theorem BackwardControl.padding (h : BackwardControl T x y D a b f C)
    (hc : 1 ≤ C) {n : ℕ} (k : ℕ) (hd : dist x y ≤ scale (-r) n) :
    D ≤ C * (C+1) * scale b k * (scale (-a) k * scale (-r) n + scale (-f) k) := by
  have hz := zero_le_one.trans hc
  refine (h.lower k).trans (le_trans ?_ (join_errors hc (scale_pos _ _).le
    (mul_nonneg (scale_pos _ _).le (scale_pos _ _).le)))
  exact mul_le_mul_of_nonneg_left (add_le_add ((h.ambient k).trans
    (mul_le_mul_of_nonneg_left (add_le_add_left
      (mul_le_mul_of_nonneg_left hd (scale_pos _ _).le) _) hz)) le_rfl)
    (mul_nonneg hz (scale_pos _ _).le)

end LedrappierYoung
