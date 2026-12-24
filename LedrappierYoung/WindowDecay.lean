import LedrappierYoung.Slack

/-!
# Exponential decay from a finite window

If each interior value is at most half a bound on the surrounding
window of radius `N`, deleting the first `N` times halves a uniform
bound on the entire tail. This argument only needs a one-sided sequence.
-/

namespace LedrappierYoung

/-- A common window and a common initial bound give a common decay rate
and prefactor, independent of the particular orbit pair. -/
theorem window_decay {N : ℕ} (hN : 0 < N) {r : ℝ} (hr : 0 < r) :
    ∃ s C : ℝ, 0 < s ∧ 1 ≤ C ∧ ∀ d : ℕ → ℝ, (∀ i, d i ≤ r) →
      (∀ n : ℕ, N ≤ n → ∀ R : ℝ, 0 < R →
        (∀ j : ℕ, n ≤ j + N → j ≤ n + N → d j ≤ 2 * R) → d n ≤ R) →
      ∀ n, d n ≤ C * scale (-s) n := by
  let s := Real.log 2 / (N : ℝ)
  have hN' : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hs : 0 < s := div_pos (Real.log_pos (by norm_num)) hN'
  have hexp : Real.exp ((N : ℝ) * -s) = 2⁻¹ := by
    rw [mul_neg, Real.exp_neg, show (N : ℝ) * s = Real.log 2 from
      mul_div_cancel₀ _ hN'.ne', Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have step (k : ℕ) : 2 * (r * scale (-s) ((k + 1) * N)) = r * scale (-s) (k * N) := by
    rw [Nat.succ_mul, scale, Nat.cast_add, add_mul, Real.exp_add, hexp, scale]
    ring
  refine ⟨s, max 1 (2 * r), hs, le_max_left _ _, ?_⟩
  intro d hd hw n
  have tail (k : ℕ) : ∀ i ≥ k * N, d i ≤ r * scale (-s) (k * N) := by
    induction k with
    | zero => intro i _; simpa [scale] using hd i
    | succ k ih =>
      intro i hi
      rw [Nat.succ_mul] at hi
      apply hw i (by omega) _ (mul_pos hr (scale_pos _ _))
      intro j hj _
      rw [step]
      exact ih j (by omega)
  let k := n / N
  have hn : n ≤ (k + 1) * N :=
    ((Nat.div_lt_iff_lt_mul hN).mp (Nat.lt_succ_self k)).le
  have hscale : scale (-s) ((k + 1) * N) ≤ scale (-s) n :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right (Nat.cast_le.mpr hn) (neg_nonpos.mpr hs.le))
  calc
    d n ≤ r * scale (-s) (k * N) := tail k n (Nat.div_mul_le_self n N)
    _ = 2 * r * scale (-s) ((k + 1) * N) := by rw [mul_assoc, step]
    _ ≤ max 1 (2 * r) * scale (-s) n :=
      mul_le_mul (le_max_right _ _) hscale (scale_pos _ _).le (by positivity)

end LedrappierYoung
