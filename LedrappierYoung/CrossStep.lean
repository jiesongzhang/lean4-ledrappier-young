import LedrappierYoung.ChartCompare

/-!
# Decay from two one-step estimates in opposite directions

The fast coordinate is controlled at the next step and the slow coordinate
at the previous step. Whenever the slow coordinate dominates, the weighted
maximum cannot decrease at any later time. Its convergence to zero thus
forces the fast estimate to control the entire orbit.
-/

open Filter
open scoped Topology

namespace LedrappierYoung

private theorem scale_next (a : ℝ) (n : ℕ) : scale a (n + 1) = scale a n * Real.exp a := by
  rw [scale, scale, Nat.cast_add, Nat.cast_one, add_mul, one_mul, Real.exp_add]

/-- Decay of the weighted maximum excludes the slow cone at every time. -/
theorem cross_decay {s u : ℕ → ℝ} {r t : ℝ} (ht : t < r)
    (hs : ∀ n, 0 ≤ s n) (hu : ∀ n, 0 ≤ u n)
    (hfast : ∀ n, s (n + 1) ≤ Real.exp (-r) * max (s n) (u n))
    (hslow : ∀ n, u n ≤ Real.exp t * max (s (n + 1)) (u (n + 1)))
    (hlim : Tendsto (fun n => scale t n * max (s n) (u n)) atTop (𝓝 0)) :
    ∀ n, max (s n) (u n) ≤ max (s 0) (u 0) * scale (-r) n := by
  have hdom (n : ℕ) : u n ≤ s n := by
    by_contra! hn
    have hp : 0 < u n := (hu n).lt_of_ne fun he => hn.not_ge (he ▸ hs n)
    apply (mul_pos (scale_pos t n) hp).not_ge
    apply ge_of_tendsto hlim
    suffices h : ∀ k ≥ n, s k < u k ∧ scale t n * u n ≤ scale t k * max (s k) (u k) from
      (eventually_ge_atTop n).mono fun k hk => (h k hk).2
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact ⟨hn, by rw [max_eq_right hn.le]⟩
    | succ k _ ih =>
      have hlt : Real.exp t * s (k + 1) < u k := by
        apply (mul_le_mul_of_nonneg_left (hfast k) (Real.exp_pos t).le).trans_lt
        rw [max_eq_right ih.1.le, ← mul_assoc, ← Real.exp_add]
        exact mul_lt_of_lt_one_left ((hs k).trans_lt ih.1)
          (Real.exp_lt_one_iff.mpr (by linarith))
      constructor
      · by_contra! he
        have h := hslow k
        rw [max_eq_left he] at h
        exact hlt.not_ge h
      · refine ih.2.trans ?_
        rw [max_eq_right ih.1.le, scale_next, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hslow k) (scale_pos _ _).le
  intro n
  induction n with
  | zero => simp [scale]
  | succ n ih =>
    rw [max_eq_left (hdom (n + 1)), scale_next, ← mul_assoc, mul_comm _ (Real.exp _)]
    exact (hfast n).trans (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le)

/-- At a negative slow exponent, bounded coordinates suffice. -/
theorem cross_decay_bounded {s u : ℕ → ℝ} {r t C : ℝ} (ht : t < r)
    (hs : ∀ n, 0 ≤ s n) (hu : ∀ n, 0 ≤ u n)
    (hfast : ∀ n, s (n + 1) ≤ Real.exp (-r) * max (s n) (u n))
    (hslow : ∀ n, u n ≤ Real.exp t * max (s (n + 1)) (u (n + 1)))
    (ht₀ : t < 0) (hbound : ∀ n, max (s n) (u n) ≤ C) :
    ∀ n, max (s n) (u n) ≤ max (s 0) (u 0) * scale (-r) n := by
  apply cross_decay ht hs hu hfast hslow
  have h := ((scale_rate t).tendsto_zero ht₀).mul_const C
  rw [zero_mul] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n => mul_nonneg (scale_pos _ _).le ((hs n).trans (le_max_left _ _)))
    (fun n => mul_le_mul_of_nonneg_left (hbound n) (scale_pos _ _).le)

end LedrappierYoung
