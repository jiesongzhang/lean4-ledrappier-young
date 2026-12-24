import LedrappierYoung.BackwardControl

/-!
# Backward chord estimates for digit coordinates

The raw stream distance `z` contracts at rate `χ`. Comparing it to the
encoded distance `D` at time `n` costs a dyadic error, which contracts
fast enough to be included in the error at rate `f`.
-/

namespace LedrappierYoung

/-- Transfer the prefix metric estimates for a pair of shifts to the
three ambient and transverse inequalities for a backward chord. -/
theorem shift_control {X : Type} [MetricSpace X] {T : X ≃ X} {x y : X}
    {χ a b f C z D : ℝ} (ha : a < χ) (hb : χ < b) (hf : f ≤ χ + Real.log 2)
    (hc : 1 ≤ C) (hz : 0 ≤ z) (hd : 0 ≤ D) (hdz : D ≤ z)
    (hcode : ∀ n, z ≤ C * (scale (χ - a) n * D + scale (-Real.log 2) n))
    (hlo : ∀ n, scale (-χ) n * z ≤ dist (T.symm^[n] x) (T.symm^[n] y))
    (hhi : ∀ n, dist (T.symm^[n] x) (T.symm^[n] y) ≤
      max (scale (-χ) n * z) (scale (-f) n)) :
    BackwardControl T x y D a b f C := by
  have mono {u v : ℝ} (h : u ≤ v) (n : ℕ) : scale u n ≤ scale v n :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n))
  have dom {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : max u v ≤ C * (u + v) :=
    (max_le (le_add_of_nonneg_right hv) (le_add_of_nonneg_left hu)).trans
      (le_mul_of_one_le_left (add_nonneg hu hv) hc)
  refine ⟨fun n => (hhi n).trans ?_, fun n => (hhi n).trans ?_, fun n => ?_⟩
  · have h0 : z ≤ dist x y := by simpa [scale] using hlo 0
    refine le_trans (max_le_max ?_ le_rfl) (dom (mul_nonneg (scale_pos _ _).le dist_nonneg)
      (scale_pos _ _).le)
    exact mul_le_mul (mono (neg_le_neg ha.le) n) h0 hz (scale_pos _ _).le
  · refine max_le ?_ ((le_max_right _ _).trans
      (dom (mul_nonneg (scale_pos _ _).le hd) (scale_pos _ _).le))
    calc
      _ ≤ scale (-χ) n * (C * (scale (χ - a) n * D + scale (-Real.log 2) n)) :=
        mul_le_mul_of_nonneg_left (hcode n) (scale_pos _ _).le
      _ = C * (scale (-a) n * D + scale (-(χ + Real.log 2)) n) := by
        rw [mul_left_comm, mul_add, ← mul_assoc]
        simp only [scale, ← Real.exp_add]
        rw [show (n : ℝ) * -χ + n * (χ - a) = n * -a by ring,
          show (n : ℝ) * -χ + n * -Real.log 2 = n * -(χ + Real.log 2) by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mono (neg_le_neg hf) n)) (zero_le_one.trans hc)
  · calc
      D ≤ z := hdz
      _ = scale χ n * (scale (-χ) n * z) := by
        rw [← mul_assoc, scale, scale, ← Real.exp_add, mul_neg, add_neg_cancel,
          Real.exp_zero, one_mul]
      _ ≤ _ := mul_le_mul ((mono hb.le n).trans (le_mul_of_one_le_left (scale_pos _ _).le hc))
        ((hlo n).trans (le_add_of_nonneg_right (scale_pos _ _).le))
        (mul_nonneg (scale_pos _ _).le hz) (mul_nonneg (zero_le_one.trans hc) (scale_pos _ _).le)

end LedrappierYoung
