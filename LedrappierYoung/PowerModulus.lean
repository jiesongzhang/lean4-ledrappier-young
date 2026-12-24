import LedrappierYoung.Balance

/-!
# A Hölder modulus from estimates at exponential scales

Choose the largest available scale index whose input radius contains
the given distance. Rounding costs a fixed factor, and a uniform bound
handles the finitely many scales before the estimates start.
-/

open Filter

namespace LedrappierYoung

/-- Bounds at all sufficiently fine scales give one Hölder constant
for all input and output distances, including zero input distance. -/
theorem power_modulus {r p α : ℝ} (hr : 0 < r) (hα : 0 < α) (ha : α * r < p) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u v : ℝ, 0 ≤ u → v ≤ 2 →
      (∀ n : ℕ, N ≤ n → u ≤ scale (-r) n → v < scale (-p) n / 8) →
      v ≤ C * u ^ α := by
  have hN := Real.rpow_pos_of_pos (scale_pos (-r) N) α
  refine ⟨max (2 / scale (-r) N ^ α) (Real.exp (r * α)),
    (Real.exp_pos _).trans_le (le_max_right _ _), fun u v hu hv h => ?_⟩
  rcases hu.eq_or_lt with rfl | hu
  · rw [Real.zero_rpow hα.ne', mul_zero]
    have hp := (mul_pos hα hr).trans ha
    have ht := ((scale_rate (-p)).tendsto_zero (neg_lt_zero.mpr hp)).div_const 8
    rw [zero_div] at ht
    exact ge_of_tendsto ht ((eventually_ge_atTop N).mono fun n hn =>
      (h n hn (scale_pos _ _).le).le)
  rcases le_total (scale (-r) N) u with hlarge | hsmall
  · calc
      _ ≤ 2 := hv
      _ = 2 / scale (-r) N ^ α * scale (-r) N ^ α := (div_mul_cancel₀ _ hN.ne').symm
      _ ≤ _ := mul_le_mul (le_max_left _ _)
        (Real.rpow_le_rpow (scale_pos _ _).le hlarge hα.le) hN.le
        ((Real.exp_pos _).le.trans (le_max_right _ _))
  have hlog : (N : ℝ) ≤ -Real.log u / r := by
    rw [le_div_iff₀ hr]
    linarith only [(Real.log_le_iff_le_exp hu).mpr hsmall]
  let n := ⌊-Real.log u / r⌋₊
  have hlow : (n : ℝ) * r ≤ -Real.log u :=
    (le_div_iff₀ hr).mp (Nat.floor_le ((Nat.cast_nonneg N).trans hlog))
  have hhigh : -Real.log u < ((n : ℝ) + 1) * r :=
    (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one _)
  have hradius : u ≤ scale (-r) n := (Real.log_le_iff_le_exp hu).mp (by linarith only [hlow])
  calc
    _ ≤ scale (-p) n / 8 := (h n (Nat.le_floor hlog) hradius).le
    _ ≤ scale (-p) n := div_le_self (scale_pos _ _).le (by norm_num)
    _ ≤ Real.exp (r * α) * u ^ α := by
      rw [scale, Real.rpow_def_of_pos hu, ← Real.exp_add, Real.exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_left ha.le (Nat.cast_nonneg n),
        mul_lt_mul_of_pos_right hhigh hα]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hu.le _)

end LedrappierYoung
