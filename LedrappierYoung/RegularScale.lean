import LedrappierYoung.ScaledFrame

/-!
# A common scale for three coordinate blocks

A single radius controls both the variation of the derivative on the
next chart and the distortion of the present chart. The cost is allowed
to have unbounded logarithm.
-/

open MeasureTheory

namespace LedrappierYoung

variable {X : Type} [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ X} {U : Set X} {J r : X → ℝ} {α ε η D M : ℝ}

structure RegularScale (μ : Measure X) (T : X ≃ X) (U : Set X)
    (J r : X → ℝ) (M α ε η : ℝ) : Prop where
  measurable : Measurable r
  pos : ∀ x, 0 < r x
  small : ∀ x, r x ≤ 1
  patch : MeasurableSet U
  full : ∀ᵐ x ∂μ, x ∈ U
  invariant : ∀ x, T x ∈ U ↔ x ∈ U
  error : ∀ x ∈ U, Real.exp η * J (T.symm x) * M * r x ^ α ≤ ε
  cost : ∀ x ∈ U, J x * r x ≤ 1
  slow : ∀ x, |Real.log (r (T x)) - Real.log (r x)| ≤ η
  past : ∀ x (n : ℕ), r x * scale (-η) n ≤ r (T.symm^[n] x)

/-- Cover the next frame cost using the log jump at the current point. -/
theorem regular_scale [IsFiniteMeasure μ] (ht : MeasurePreserving T μ μ) (hi : MeasurePreserving T.symm μ μ)
    (hu : MeasurableSet U) (hf : ∀ᵐ x ∂μ, x ∈ U) (hv : ∀ x, T x ∈ U ↔ x ∈ U)
    (hJ : Measurable J) (hj : ∀ x, 1 ≤ J x)
    (hD : ∀ x ∈ U, |Real.log (J (T.symm x)) - Real.log (J x)| ≤ D)
    (hM : 1 ≤ M) (ha : 0 < α) (he : 0 < ε) (hη : 0 < η) :
    ∃ (r : X → ℝ) (V : Set X), V ⊆ U ∧ RegularScale μ T V J r M α ε η := by
  let B := Real.exp η * Real.exp |D| * M
  have hb : 1 ≤ B := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (Real.one_le_exp_iff.mpr hη.le)
      (Real.one_le_exp_iff.mpr (abs_nonneg D))) hM
  have hpos (x) := zero_lt_one.trans_le (hj x)
  have hlog : ∀ᵐ x ∂μ, |Real.log (B * J (T.symm x)) - Real.log (B * J x)| ≤ D := by
    filter_upwards [hf] with x hx
    have h₀ := (zero_lt_one.trans_le hb).ne'
    rw [Real.log_mul h₀ (hpos _).ne', Real.log_mul h₀ (hpos _).ne', add_sub_add_left_eq_sub]
    exact hD _ hx
  obtain ⟨r, V, hm, hp, hs, hmV, hfV, hvV, h₁, h₂, h₃, h₄⟩ :=
    chart_radius ht hi ((measurable_const (a := B)).mul hJ)
      (fun x => one_le_mul_of_one_le_of_one_le hb (hj x)) hlog ha he hη
  refine ⟨r, U ∩ V, Set.inter_subset_left, hm, hp, hs, hu.inter hmV, hf.and hfV,
    fun x => and_congr (hv x) (hvV x), ?_, ?_, h₃, h₄⟩
  · intro x hx
    have hex : J (T.symm x) ≤ Real.exp |D| * J x := by
      apply (Real.log_le_log_iff (hpos _) (mul_pos (Real.exp_pos _) (hpos _))).mp
      rw [Real.log_mul (Real.exp_pos _).ne' (hpos _).ne', Real.log_exp]
      exact sub_le_iff_le_add.mp ((abs_le.mp (hD _ hx.1)).2.trans (le_abs_self _))
    refine le_trans ?_ (h₁ x hx.2)
    refine mul_le_mul_of_nonneg_right (le_trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hex (Real.exp_pos η).le)
        (zero_le_one.trans hM)) (le_of_eq ?_)) (Real.rpow_nonneg (hp x).le _)
    rw [Pi.mul_apply]
    unfold B
    ring
  · intro x hx
    exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (hpos x).le hb)
      (hp x).le).trans (h₂ x hx.2)

namespace RegularScale

variable (R : RegularScale μ T U J r M α ε η)
include R

theorem mem {x} (hx : x ∈ U) (n : ℕ) : T.symm^[n] x ∈ U := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← R.invariant, T.apply_symm_apply]
    exact ih

theorem distortion {x} (hx : x ∈ U) (n : ℕ) :
    4 / r (T.symm^[n] x) * J (T.symm^[n] x) ≤ (4 / (r x)^2) * scale (2*η) n := by
  let y := T.symm^[n] x
  have hp := R.pos y
  have hq := R.pos x
  have hb := R.past x n
  calc
    _ ≤ 4 / r y * (1 / r y) := mul_le_mul_of_nonneg_left
      ((le_div_iff₀ hp).mpr (R.cost _ (R.mem hx n))) (by positivity)
    _ = 4 / (r y)^2 := by ring
    _ ≤ 4 / (r x * scale (-η) n)^2 :=
      div_le_div_of_nonneg_left (by norm_num) (pow_pos (mul_pos hq (scale_pos _ _)) _)
        (pow_le_pow_left₀ (mul_pos hq (scale_pos _ _)).le hb _)
    _ = _ := by
      rw [mul_pow, div_mul_eq_div_div, div_eq_mul_inv _ (_ ^ 2), scale, scale,
        ← Real.exp_nat_mul, ← Real.exp_neg]
      ring_nf

end RegularScale
end LedrappierYoung
