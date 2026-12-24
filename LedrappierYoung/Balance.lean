import LedrappierYoung.ChartCompare

/-!
# Balancing two exponential errors

Choosing the backward time `k = ⌊t n⌋` makes both errors exponentially
small. Rounding down costs at most a constant factor in the second term.
-/

open Filter
open scoped Topology

namespace LedrappierYoung

/-- Separate the growth over the forward segment from the growth over
the extra backward steps. This also allows a different target scale. -/
private theorem weighted_balance {a b f p q t C d : ℝ} (hq : 0 < q) (hab : a ≤ b)
    (hbf : b < f) (ht : 0 < t) (hp : q + (b - a) * t < p) (hf : q < (f - b) * t)
    (hc : 0 < C) (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, ∀ j ≤ n,
      C * (scale q j * scale b k) * (scale (-a) k * scale (-p) n + scale (-f) k) < d := by
  have decay {u : ℝ} (hu : u < 0) : Tendsto (scale u) atTop (𝓝 0) := by
    unfold scale
    simpa only [Real.exp_nat_mul] using tendsto_pow_atTop_nhds_zero_of_lt_one
      (Real.exp_pos u).le (Real.exp_lt_one_iff.mpr hu)
  have h₁ := decay (sub_neg.mpr hp)
  have h₂ := (decay (sub_neg.mpr hf)).const_mul (Real.exp (f - b))
  have h := (h₁.add h₂).const_mul C
  rw [mul_zero, add_zero, mul_zero] at h
  filter_upwards [h.eventually_lt_const hd] with n hn
  let k := ⌊t * n⌋₊
  have hk : (k : ℝ) ≤ t * n := Nat.floor_le (by positivity)
  have hk' : t * n < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨k, fun j hj => lt_of_le_of_lt ?_ hn⟩
  have hjq := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hq.le
  rw [mul_assoc C, mul_add]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hc.le
  · simp only [scale, ← Real.exp_add, Real.exp_le_exp]
    linarith only [hjq, mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hab)]
  · simp only [scale, ← Real.exp_add, Real.exp_le_exp]
    linarith only [hjq, mul_lt_mul_of_pos_right hk' (sub_pos.mpr hbf)]

/-- One choice of backward time controls all steps of the forward segment. -/
theorem balance_scales {a b f p t C d : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbf : b < f)
    (ht : 0 < t) (hp : b + (b - a) * t < p) (hf : b < (f - b) * t) (hc : 0 < C) (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, ∀ j ≤ n,
      C * scale b (j+k) * (scale (-a) k * scale (-p) n + scale (-f) k) < d := by
  filter_upwards [weighted_balance (ha.trans_le hab) hab hbf ht hp hf hc hd] with n hn
  obtain ⟨k, hk⟩ := hn
  refine ⟨k, fun j hj => ?_⟩
  simpa only [scale, Nat.cast_add, add_mul, Real.exp_add] using hk j hj

/-- A finer initial scale places the combined error inside the padding
of a grid cell at rate `p`. -/
theorem pad_scales {a b f p r t C : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbf : b < f)
    (ht : 0 < t) (hp : b + (b - a) * t < p) (hf : p < (f - b) * t)
    (hr : 2 * p - b ≤ r) (hc : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ∃ k : ℕ,
      C * scale b k * (scale (-a) k * scale (-r) n + scale (-f) k) < scale (-p) n / 8 := by
  have hp₀ : 0 < p := (add_pos_of_pos_of_nonneg (ha.trans_le hab)
    (mul_nonneg (sub_nonneg.mpr hab) ht.le)).trans hp
  have hr' : p + (b - a) * t < r := by linarith only [hr, hp]
  filter_upwards [weighted_balance hp₀ hab hbf ht hr' hf hc
    (by norm_num : (0 : ℝ) < 1 / 8)] with n hn
  obtain ⟨k, hk⟩ := hn
  refine ⟨k, (mul_lt_mul_iff_of_pos_left (scale_pos p n)).mp ?_⟩
  calc
    _ = C * (scale p n * scale b k) * (scale (-a) k * scale (-r) n + scale (-f) k) := by ring
    _ < 1 / 8 := hk n le_rfl
    _ = _ := by
      rw [← mul_div_assoc, scale, scale, ← Real.exp_add, mul_neg, add_neg_cancel, Real.exp_zero]

/-- Pick an intermediate grid rate and then a sufficiently narrow band
around `χ`. The backward time ratio satisfies `(f - χ) * t = f`. -/
theorem exists_pad_balance {χ f r : ℝ} (hχ : 0 < χ) (hf : χ < f) (hr : χ < r) :
    ∃ a b t p : ℝ, 0 < a ∧ a < χ ∧ χ < b ∧ b < f ∧ 0 < t ∧
      b + (b - a) * t < p ∧ p < (f - b) * t ∧ 2 * p - b ≤ r := by
  obtain ⟨p, hp, hpr⟩ := exists_between (lt_min hf (show χ < (χ + r) / 2 by linarith))
  obtain ⟨hpf, hpr⟩ := lt_min_iff.mp hpr
  let t := χ / (f - χ) + 1
  have hd := sub_pos.mpr hf
  have ht : 0 < t := by unfold t; positivity
  have he : (f - χ) * t = f := by
    unfold t
    rw [mul_add, mul_div_cancel₀ _ hd.ne', mul_one]
    ring
  obtain ⟨ε, hε, hsmall⟩ := exists_between (lt_min hχ (lt_min
    (div_pos (sub_pos.mpr hp) (show 0 < 1 + 2 * t by positivity))
    (div_pos (sub_pos.mpr hpf) ht)))
  obtain ⟨h₀, h₁, h₂⟩ := (lt_min_iff.mp hsmall).imp_right lt_min_iff.mp
  rw [lt_div_iff₀ (by positivity)] at h₁ h₂
  refine ⟨χ - ε, χ + ε, t, p, sub_pos.mpr h₀, sub_lt_self _ hε, lt_add_of_pos_right _ hε,
    ?_, ht, ?_, ?_, ?_⟩
  · linarith only [h₁, hpf, mul_pos hε ht]
  · linarith only [h₁]
  · linarith only [h₂, he]
  · linarith only [hpr, hε]

end LedrappierYoung
