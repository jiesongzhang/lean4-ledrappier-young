import ShiftModel

/-!
# A real coordinate for binary futures

Each digit has weight `b⁻¹` times the preceding weight. For `b > 2`,
the sum of all later weights is strictly smaller than the current one.
The first differing digit thus separates any two distinct futures.
Deleting a common first digit multiplies distances by `b`. Since `b > 2`,
the coordinate is also 1-Lipschitz for the dyadic prefix metric.
-/

open InvariantGraphs.ShiftModel

namespace LedrappierYoung.Fast.ShiftExample

attribute [local instance] PiNat.metricSpace

private theorem binary_sum_lt_one {b : ℝ} (hb : 2 < b) :
    (∑' n : ℕ, b⁻¹ ^ (n+1)) < (1 : ℝ) := by
  have hb₀ : 0 < b := by linarith
  have h₀ : 0 ≤ b⁻¹ := by positivity
  have h₁ : b⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have h₂ : b⁻¹ < (2 : ℝ)⁻¹ := (inv_lt_inv₀ hb₀ zero_lt_two).mpr hb
  have h₃ : (1 - b⁻¹)⁻¹ < 2 := (inv_lt_iff_one_lt_mul₀ (by linarith)).mpr (by linarith)
  have h := (summable_geometric_of_lt_one h₀ h₁).tsum_eq_zero_add
  rw [tsum_geometric_of_lt_one h₀ h₁, pow_zero] at h
  linarith only [h, h₃]

/-- Every base greater than two gives a bounded injective 1-Lipschitz coordinate
with controlled expansion on each first-symbol cylinder. -/
theorem binary_coordinate_lipschitz {b : ℝ} (hb : 2 < b) :
    ∃ f : (ℕ → Bool) → ℝ, Measurable f ∧ (∀ x, |f x| ≤ 1) ∧ Function.Injective f ∧
      (∀ x y : ℕ → Bool, x 0 = y 0 →
        dist (f (fun n => x (n+1))) (f (fun n => y (n+1))) ≤ b * dist (f x) (f y)) ∧
      ∀ x y, dist (f x) (f y) ≤ dist x y := by
  have hb₀ : 0 < b := by linarith
  have hg : Summable (fun n : ℕ => b⁻¹ ^ (n+1)) := by
    simpa only [pow_succ] using (summable_geometric_of_lt_one
      (show 0 ≤ b⁻¹ by positivity) (inv_lt_one_of_one_lt₀ (by linarith))).mul_right b⁻¹
  let d (a : Bool) : ℝ := if a then 1 else 0
  let u (x : ℕ → Bool) (n : ℕ) := d (x n) * b⁻¹ ^ (n+1)
  let f (x : ℕ → Bool) := ∑' n, u x n
  have hu (x : ℕ → Bool) (n : ℕ) : 0 ≤ u x n ∧ u x n ≤ b⁻¹ ^ (n+1) := by
    cases h : x n <;> simp [u, d, h, pow_nonneg hb₀.le]
  have hs (x : ℕ → Bool) : Summable (u x) :=
    .of_nonneg_of_le (fun n => (hu x n).1) (fun n => (hu x n).2) hg
  have hf (x : ℕ → Bool) : 0 ≤ f x ∧ f x < 1 :=
    ⟨tsum_nonneg fun n => (hu x n).1,
      ((hs x).tsum_le_tsum (fun n => (hu x n).2) hg).trans_lt (binary_sum_lt_one hb)⟩
  have step (x : ℕ → Bool) : b * f x = d (x 0) + f (tail x) := by
    have scale (a : ℝ) (n : ℕ) : b * (a * b⁻¹ ^ (n+1)) = a * b⁻¹ ^ n := by
      rw [pow_succ', mul_left_comm, ← mul_assoc b, mul_inv_cancel₀ hb₀.ne', one_mul]
    unfold f
    rw [← tsum_mul_left, ((hs x).mul_left b).tsum_eq_zero_add]
    simp only [u, scale, pow_zero, mul_one, tail]
  have shift (x y : ℕ → Bool) (h : x 0 = y 0) :
      f (tail x) - f (tail y) = b * (f x - f y) := by
    rw [mul_sub, step, step, h, add_sub_add_left_eq_sub]
  have head (x y : ℕ → Bool) (h : f x = f y) : x 0 = y 0 := by
    have he : d (x 0) + f (tail x) = d (y 0) + f (tail y) := by rw [← step, ← step, h]
    cases hx : x 0 <;> cases hy : y 0 <;> try rfl
    all_goals
      simp only [d, hx, hy, Bool.false_eq_true, ite_false, ite_true] at he
      linarith [hf (tail x), hf (tail y)]
  refine ⟨f, ?_, fun x => (abs_of_nonneg (hf x).1).le.trans (hf x).2.le, ?_, ?_, ?_⟩
  · exact Measurable.tsum (f := fun n x => u x n) fun n =>
      ((measurable_of_countable d).comp (measurable_pi_apply n)).mul_const _
  · intro x y he
    funext n
    induction n generalizing x y with
    | zero => exact head x y he
    | succ n ih =>
      apply ih (x := tail x) (y := tail y)
      rw [← sub_eq_zero, shift x y (head x y he), he, sub_self, mul_zero]
  · intro x y h
    change dist (f (tail x)) (f (tail y)) ≤ _
    rw [Real.dist_eq, Real.dist_eq, shift x y h, abs_mul, abs_of_pos hb₀]
  · have hc (n : ℕ) (x y : ℕ → Bool) (hp : ∀ i < n, x i = y i) :
        |f x - f y| ≤ (1 / 2 : ℝ) ^ n := by
      induction n generalizing x y with
      | zero =>
        rw [pow_zero, abs_le]
        constructor <;> linarith [hf x, hf y]
      | succ n ih =>
        have h := ih (tail x) (tail y) fun i hi => hp (i+1) (Nat.succ_lt_succ hi)
        rw [shift x y (hp 0 (Nat.zero_lt_succ n)), abs_mul, abs_of_pos hb₀] at h
        rw [pow_succ]
        linarith only [h, mul_le_mul_of_nonneg_right hb.le (abs_nonneg (f x - f y))]
    intro x y
    rcases eq_or_ne x y with rfl | h
    · simp
    rw [Real.dist_eq, PiNat.dist_eq_of_ne h]
    exact hc _ x y (PiNat.mem_cylinder_firstDiff x y)

/-- Every base greater than two gives a bounded injective coordinate with
controlled expansion on each first-symbol cylinder. -/
theorem binary_coordinate {b : ℝ} (hb : 2 < b) :
    ∃ f : (ℕ → Bool) → ℝ, Measurable f ∧ (∀ x, |f x| ≤ 1) ∧ Function.Injective f ∧
      ∀ x y : ℕ → Bool, x 0 = y 0 →
        dist (f (fun n => x (n+1))) (f (fun n => y (n+1))) ≤ b * dist (f x) (f y) := by
  obtain ⟨f, hm, hbnd, hi, hs, _⟩ := binary_coordinate_lipschitz hb
  exact ⟨f, hm, hbnd, hi, hs⟩

end LedrappierYoung.Fast.ShiftExample
