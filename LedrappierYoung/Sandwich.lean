import RateBridge

open Filter SmoothDynamics.GrowthTransport
open scoped Topology

namespace LedrappierYoung

theorem polynomial_loss_rate : HasRate (fun n : ℕ => ((n : ℝ) + 1)^2) 0 := by
  have h : HasRate (fun n : ℕ => (n : ℝ)) 0 := by
    refine ⟨(eventually_gt_atTop 0).mono fun n hn => Nat.cast_pos.mpr hn, ?_⟩
    simpa only [Function.comp_def, pow_one, one_mul, add_zero, div_eq_inv_mul] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [Nat.cast_add, Nat.cast_one, zero_add, pow_two] using h.succ.mul h.succ

open InvariantGraphs.RateBridge

/-- A lower estimate and two successive upper estimates force the same
exponential rate. All three comparisons allow a quadratic loss. -/
theorem rate_sandwich {p e s l d u v w : ℕ → ℝ} {P E S L D : ℝ}
    (hp : HasRate p P) (he : HasRate e E) (hs : HasRate s S) (hl : HasRate l L)
    (hd : HasRate d D) (hw : HasRate w (P - S + L))
    (h₁ : ∀ᶠ n in atTop, e n * d n ≤ ((n : ℝ) + 1)^2 * (u n * s n))
    (h₂ : ∀ᶠ n in atTop, p n * u n ≤ ((n : ℝ) + 1)^2 * (v n * e n))
    (h₃ : ∀ᶠ n in atTop, v n * l n ≤ ((n : ℝ) + 1)^2 * (w n * d n)) :
    HasRate u (E - S + D) := by
  let C (n : ℕ) := ((n : ℝ) + 1)^2
  have hc : HasRate C 0 := polynomial_loss_rate
  have low := rate_div (he.mul hd) (hc.mul hs)
  have high := rate_div (hc.mul ((rate_div (hc.mul (hw.mul hd)) hl).mul he)) hp
  rw [show E + D - (0 + S) = E - S + D by ring] at low
  rw [show 0 + (0 + (P - S + L + D) - L + E) - P = E - S + D by ring] at high
  have hlow : ∀ᶠ n in atTop, e n * d n / (C n * s n) ≤ u n := by
    filter_upwards [h₁, hc.1, hs.1] with n h hn hsn
    rw [div_le_iff₀ (mul_pos hn hsn), mul_left_comm]
    exact h
  have hu := (low.1.and hlow).mono fun _ hn => hn.1.trans_le hn.2
  refine ⟨hu, tendsto_of_tendsto_of_tendsto_of_le_of_le' low.2 high.2 ?_ ?_⟩
  · filter_upwards [low.1, hlow] with n hn hb
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hn hb) (by positivity)
  · filter_upwards [hu, h₂, h₃, hp.1, he.1, hl.1, hc.1] with n hn h2 h3 hpn hen hln hcn
    refine mul_le_mul_of_nonneg_left (Real.log_le_log hn ?_) (by positivity)
    rw [le_div_iff₀' hpn]
    exact h2.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right ((le_div_iff₀ hln).mpr h3) hen.le) hcn.le)

end LedrappierYoung
