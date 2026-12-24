import LedrappierYoung.LyapunovWeight

/-!
# Square summability from growth in both time directions

For a vector in one Lyapunov block, the weight cancels its exponential
growth. Half the remaining penalty absorbs the error in the growth rate.
No uniform convergence over the block is needed.
-/

open Filter
open scoped Topology

namespace LedrappierYoung

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {c δ : ℝ}

theorem summable_lyap_half (hδ : 0 < δ) (u : ℕ → E)
    (h : Tendsto (fun n : ℕ => Real.log ‖u n‖ / (n : ℝ)) atTop (𝓝 c)) :
    Summable (fun n : ℕ => ‖Real.exp (-c * (n : ℝ) - δ * n) • u n‖ ^ 2) := by
  refine Summable.of_norm_bounded_eventually
    (Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr hδ)) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [h.eventually_lt_const (lt_add_of_pos_right c (half_pos hδ)),
    eventually_gt_atTop 0] with n hn hn₀
  have hn' := (div_lt_iff₀ (Nat.cast_pos.mpr hn₀ : (0 : ℝ) < n)).mp hn
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine le_trans (pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (Real.le_exp_log _) (Real.exp_pos _).le) 2) ?_
  rw [← Real.exp_add, sq, ← Real.exp_add, Real.exp_le_exp]
  linarith only [hn']

/-- The two pointwise Lyapunov limits suffice for square summability of the
weighted orbit. At a zero of the orbit we only use `x ≤ exp (log x)`. -/
theorem summable_lyap (hδ : 0 < δ) (P : ℤ → E →L[ℝ] E) (v : E)
    (hf : Tendsto (fun n : ℕ => Real.log ‖P (n : ℤ) v‖ / (n : ℝ)) atTop (𝓝 c))
    (hb : Tendsto (fun n : ℕ => Real.log ‖P (-(n : ℤ)) v‖ / (n : ℝ)) atTop (𝓝 (-c))) :
    Summable (fun k : ℤ => ‖lyapWeight c δ k • P k v‖ ^ 2) := by
  apply Summable.of_nat_of_neg
  · refine (summable_lyap_half hδ (fun n => P n v) hf).congr fun n => ?_
    rw [lyapWeight, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  · refine (summable_lyap_half hδ (fun n => P (-(n : ℤ)) v) hb).congr fun n => ?_
    rw [lyapWeight, Int.cast_neg, Int.cast_natCast, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n), neg_mul_neg, neg_neg]

/-- Reversing the cocycle changes the sign of the compensation rate. -/
theorem summable_lyap_reverse {P : ℤ → E →L[ℝ] E} {v : E}
    (h : Summable (fun k : ℤ => ‖lyapWeight c δ k • P k v‖ ^ 2)) :
    Summable (fun k : ℤ => ‖lyapWeight (-c) δ k • P (-k) v‖ ^ 2) := by
  refine (h.comp_injective (neg_injective : Function.Injective (fun k : ℤ => -k))).congr
    fun k => ?_
  change ‖lyapWeight c δ (-k) • P (-k) v‖ ^ 2 = _
  rw [lyapWeight, lyapWeight, Int.cast_neg, abs_neg, neg_mul_neg, neg_neg]

end LedrappierYoung
