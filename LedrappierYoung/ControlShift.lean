import LedrappierYoung.Bands

/-!
# Transverse comparisons after a delayed start

The additive fast term controls the initial time by compactness. Each
additional step costs one fixed factor, independent of the two points
and of the transverse coordinate.
-/

open Metric Set

namespace LedrappierYoung.BackwardControl

variable {X : Type} [MetricSpace X] {T : X ≃ X}
    {x y : X} {a b f C K D : ℝ}

private theorem adjust_sum {u v u' v' : ℝ} (hc : 0 ≤ C)
    (hu : u ≤ K * u') (hv : v ≤ K * v') :
    C * (u + v) ≤ K * C * (u' + v') := by
  rw [mul_comm K C, mul_assoc, mul_add K]
  exact mul_le_mul_of_nonneg_left (add_le_add hu hv) hc

private theorem scale_prev (r : ℝ) (n : ℕ) :
    scale (-r) n = Real.exp r * scale (-r) (n + 1) := by
  rw [scale, scale, ← Real.exp_add, Nat.cast_succ]
  congr 1
  ring

/-- Move the starting point forward by one step. The factor `R` bounds
the Lipschitz constant of the inverse and is at least one. -/
private theorem shift_one {R : ℝ}
    (hi : dist (T.symm x) (T.symm y) ≤ R * dist x y) (hr : 1 ≤ R)
    (hb : 0 < b) (ha : Real.exp a * R ≤ K) (hf : Real.exp f ≤ K)
    (hd : dist x y ≤ K) (hk : 2 ≤ K) (hc : 1 ≤ C) (hD : 0 ≤ D) (hD' : D ≤ 2)
    (h : BackwardControl T (T.symm x) (T.symm y) D a b f C) :
    BackwardControl T x y D a b f (K * C) := by
  have hk₁ : 1 ≤ K := by linarith only [hk]
  have hk₀ := zero_le_one.trans hk₁
  have hc₀ := zero_le_one.trans hc
  have hz {u v : ℝ} (hu : u ≤ K) (hv : 0 ≤ v) : u ≤ K * C * (v + 1) :=
    (hu.trans (le_mul_of_one_le_right hk₀ hc)).trans
      (le_mul_of_one_le_right (mul_nonneg hk₀ hc₀) (le_add_of_nonneg_left hv))
  have he (n : ℕ) : scale (-f) n ≤ K * scale (-f) (n + 1) := by
    rw [scale_prev f n]
    exact mul_le_mul_of_nonneg_right hf (scale_pos _ _).le
  have hu (n : ℕ) {s t : ℝ} (ht : 0 ≤ t) (hst : s ≤ R * t) :
      C * (scale (-a) n * s + scale (-f) n) ≤
      K * C * (scale (-a) (n + 1) * t + scale (-f) (n + 1)) := by
    refine adjust_sum hc₀ ?_ (he n)
    refine (mul_le_mul_of_nonneg_left hst (scale_pos _ _).le).trans ?_
    rw [scale_prev a n, mul_assoc, mul_left_comm _ R, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ha (mul_nonneg (scale_pos _ _).le ht)
  constructor
  · rintro (_ | n)
    · simp only [Function.iterate_zero_apply, scale, Nat.cast_zero, zero_mul, Real.exp_zero, one_mul]
      exact hz hd dist_nonneg
    · rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      exact (h.ambient n).trans (hu n dist_nonneg hi)
  · rintro (_ | n)
    · simp only [Function.iterate_zero_apply, scale, Nat.cast_zero, zero_mul, Real.exp_zero, one_mul]
      exact hz hd hD
    · rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      exact (h.upper n).trans (hu n hD (le_mul_of_one_le_left hD hr))
  · rintro (_ | n)
    · simp only [Function.iterate_zero_apply, scale, Nat.cast_zero, zero_mul, Real.exp_zero, mul_one]
      exact hz (hD'.trans hk) dist_nonneg
    · rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      have hm : scale b n ≤ scale b (n + 1) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by simp) hb.le)
      refine (h.lower n).trans ((adjust_sum (mul_nonneg hc₀ (scale_pos _ _).le)
        (le_mul_of_one_le_left dist_nonneg hk₁) (he n)).trans ?_)
      rw [← mul_assoc K C]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (mul_nonneg hk₀ hc₀))
        (add_nonneg dist_nonneg (scale_pos _ _).le)

/-- Comparisons starting after any delay pull back to the original
points. The new constant depends measurably on the old one. -/
theorem of_shift [CompactSpace X]
    (hi : ∃ L : ℝ, 0 < L ∧ ∀ x y, dist (T.symm x) (T.symm y) ≤ L * dist x y)
    (ha : 0 < a) (hb : 0 < b) (hf : 0 < f) :
    ∃ H : ℕ → ℝ → ℝ, (∀ n, Measurable (H n)) ∧
      ∀ (n : ℕ) (C : ℝ), 1 ≤ C → 1 ≤ H n C ∧
        ∀ (x y : X) (D : ℝ), 0 ≤ D → D ≤ 2 →
          BackwardControl T (T.symm^[n] x) (T.symm^[n] y) D a b f C →
          BackwardControl T x y D a b f (H n C) := by
  obtain ⟨L, hl, hL⟩ := hi
  let R := L + 1
  let K := max (max 2 (diam (univ : Set X))) (Real.exp (a + f) * R)
  have hr : 1 ≤ R := le_add_of_nonneg_left hl.le
  have hk : 2 ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hk₁ : 1 ≤ K := by linarith only [hk]
  have hd (x y : X) : dist x y ≤ K :=
    (dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)).trans
      ((le_max_right _ _).trans (le_max_left _ _))
  have hR (x y : X) : dist (T.symm x) (T.symm y) ≤ R * dist x y :=
    (hL x y).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg)
  have h₁ : Real.exp a * R ≤ K :=
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (le_add_of_nonneg_right hf.le))
      (zero_le_one.trans hr)).trans (le_max_right _ _)
  have h₂ : Real.exp f ≤ K :=
    ((Real.exp_le_exp.mpr (le_add_of_nonneg_left ha.le)).trans
      (le_mul_of_one_le_right (Real.exp_pos _).le hr)).trans (le_max_right _ _)
  refine ⟨fun n C => K ^ n * C, fun _ => measurable_const.mul measurable_id, ?_⟩
  intro n C hc
  have bound (j : ℕ) : 1 ≤ K ^ j * C := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hk₁) hc
  refine ⟨bound n, ?_⟩
  dsimp only
  induction n with
  | zero =>
    intro x y D _ _ h
    simpa only [pow_zero, one_mul, Function.iterate_zero_apply] using h
  | succ n ih =>
    intro x y D hD hD' h
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at h
    rw [pow_succ', mul_assoc]
    exact shift_one (hR x y) hr hb h₁ h₂ (hd x y) hk (bound n) hD hD' (ih _ _ _ hD hD' h)

end LedrappierYoung.BackwardControl
