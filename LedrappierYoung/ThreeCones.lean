import LedrappierYoung.SectionCone

/-!
# Three components with separated exponential rates

Use the two-component cone estimate twice. If the slow component ever
dominates, its weighted value cannot tend to zero. After excluding this
possibility, a chord with vanishing initial fast component stays in the
middle cone and inherits both bounds for the middle rate.
-/

open Filter
open scoped Topology

namespace LedrappierYoung

/-- The weighted limit excludes strict slow dominance. Every chord obeys
the upper estimate, and an initially transverse chord has the lower
estimate as well. Both reverse estimates are required only in their cones. -/
theorem three_cones {s w u : ℕ → ℝ} {r b a t : ℝ}
    (hta : t < a) (hab : a ≤ b) (hbr : b < r)
    (hs : ∀ n, 0 ≤ s n) (hw : ∀ n, 0 ≤ w n) (hu : ∀ n, 0 ≤ u n)
    (hS : ∀ n, s (n + 1) ≤ Real.exp (-r) * max (s n) (max (w n) (u n)))
    (hW : ∀ n, w (n + 1) ≤ Real.exp (-a) * max (s n) (max (w n) (u n)))
    (hW' : ∀ n, max (s n) (u n) ≤ w n → w n ≤ Real.exp b * w (n + 1))
    (hU : ∀ n, max (s n) (w n) ≤ u n → u n ≤ Real.exp t * u (n + 1))
    (hlim : Tendsto (fun n => scale t n * max (s n) (max (w n) (u n))) atTop (𝓝 0)) :
    (∀ n, max (s n) (max (w n) (u n)) ≤ max (s 0) (max (w 0) (u 0)) * scale (-a) n) ∧
    (s 0 = 0 → (max (s 0) (max (w 0) (u 0)) = w 0 ∧
      ∀ n, w 0 ≤ scale b n * max (s n) (max (w n) (u n)))) := by
  have hstep (n : ℕ) : max (s (n + 1)) (w (n + 1)) ≤
      Real.exp (-a) * max (s n) (max (w n) (u n)) :=
    max_le ((hS n).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (neg_le_neg (hab.trans hbr.le)))
      ((hs n).trans (le_max_left _ _)))) (hW n)
  have hdom (n : ℕ) : u n ≤ max (s n) (w n) := by
    by_contra! hn
    have hpos := ((hs n).trans (le_max_left _ _)).trans_lt hn
    have htail := cross_lower (s := fun j => max (s (n + j)) (w (n + j)))
      (w := fun j => u (n + j)) hta (fun j => hu _) hn.le
      (fun j hj => by
        have h := hstep (n + j)
        rw [← max_assoc, max_eq_right hj] at h
        exact h)
      (fun j hj => (hU _ hj).trans (mul_le_mul_of_nonneg_left
        (le_max_right _ _) (Real.exp_pos _).le))
    apply (mul_pos (scale_pos t n) hpos).not_ge
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop n] with m hm
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
    refine (mul_le_mul_of_nonneg_left (htail j).2 (scale_pos t n).le).trans ?_
    rw [← mul_assoc, scale, scale, scale, Nat.cast_add, add_mul, Real.exp_add]
    exact mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _))
      (by positivity)
  have he (n : ℕ) : max (s n) (max (w n) (u n)) = max (s n) (w n) := by
    rw [← max_assoc, max_eq_left (hdom n)]
  constructor
  · intro n
    induction n with
    | zero => simp [scale]
    | succ n ih =>
      rw [he (n + 1)]
      refine (hstep n).trans ((mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le).trans_eq ?_)
      rw [scale, scale, Nat.cast_succ, add_mul, one_mul, Real.exp_add]
      ring
  · intro h0
    have hstart : s 0 ≤ w 0 := h0.symm ▸ hw 0
    refine ⟨(he 0).trans (max_eq_right hstart), fun n => ?_⟩
    have hmid := cross_lower hbr hw hstart
      (fun j hj => by simpa only [he j, max_eq_right hj] using hS j)
      (fun j hj => (hW' j (max_le hj ((hdom j).trans (max_eq_right hj).le))).trans
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_pos _).le))
    rw [he n, max_eq_right (hmid n).1]
    exact (hmid n).2

end LedrappierYoung
