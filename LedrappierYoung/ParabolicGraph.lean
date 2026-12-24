import LedrappierYoung.WeightedOrbit

/-!
# A nonlinear fast graph

The quadratic term bends the fast direction into a parabola.
The weighted orbit theorem gives uniqueness at each horizontal coordinate.
Invariance and the explicit contraction on the curve then identify the graph.
-/

open Metric

namespace LedrappierYoung

/-- A triangular map with linear part `diag(1/4, 1/2)` at the origin. -/
noncomputable def parabolicMap (x : ℝ × ℝ) : ℝ × ℝ :=
  (x.1 / 4, x.2 / 2 + x.1 ^ 2 / 16)

private noncomputable def verticalInverse := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ

private theorem third_scale (n : ℕ) : scale (-Real.log 3) n = (1 / 3 : ℝ) ^ n := by
  rw [scale, Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num), one_div]

private theorem parabolic_step (n : ℕ)
    (x : ℝ × ℝ) (hx : x ∈ closedBall 0 (scale (-Real.log 3) n))
    (y : ℝ × ℝ) (hy : y ∈ closedBall 0 (scale (-Real.log 3) n)) :
    dist (parabolicMap x).1 (parabolicMap y).1 ≤ Real.exp (-Real.log 4) * dist x y ∧
    dist (x.2 - verticalInverse (parabolicMap x).2)
      (y.2 - verticalInverse (parabolicMap y).2) ≤ 1 / 4 * dist x y := by
  have bound (z : ℝ × ℝ) (hz : z ∈ closedBall 0 (scale (-Real.log 3) n)) : |z.1| ≤ 1 := by
    rw [mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, third_scale] at hz
    exact (le_max_left _ _).trans (hz.trans (pow_le_one₀ (by norm_num) (by norm_num)))
  have hd : |x.1 - y.1| ≤ dist x y := by
    rw [Prod.dist_eq, Real.dist_eq]
    exact le_max_left _ _
  constructor
  · rw [Real.exp_neg, Real.exp_log (by norm_num), Real.dist_eq]
    change |x.1 / 4 - y.1 / 4| ≤ _
    rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith only [hd]
  · have hsum : |x.1 + y.1| ≤ 2 := (abs_add_le _ _).trans (by linarith [bound x hx, bound y hy])
    rw [Real.dist_eq]
    change |x.2 - 2 * (x.2 / 2 + x.1 ^ 2 / 16) - (y.2 - 2 * (y.2 / 2 + y.1 ^ 2 / 16))| ≤ _
    rw [show x.2 - 2 * (x.2 / 2 + x.1 ^ 2 / 16) - (y.2 - 2 * (y.2 / 2 + y.1 ^ 2 / 16)) =
      -((x.1 - y.1) * (x.1 + y.1)) / 8 by ring, abs_div, abs_neg, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    linarith only [mul_le_mul hd hsum (abs_nonneg _) dist_nonneg]

private theorem parabolic_unique :
    ∃ p : ℝ → ℝ × ℝ, ∀ x : ℝ × ℝ,
      (∀ n : ℕ, dist (parabolicMap^[n] x) 0 ≤ (1 / 3 : ℝ) ^ n) → |x.1| ≤ 1 ∧ x = p x.1 := by
  have gap : WeightGap (Real.log 3) (Real.log 4) (1 / 4) 2 := by
    refine ⟨Real.log_lt_log (by norm_num) (by norm_num), by norm_num, ?_⟩
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have hA : MeasurableSet {s : ℝ | |s| ≤ 1} :=
    (isClosed_le continuous_abs continuous_const).measurableSet
  obtain ⟨w, _, hw⟩ := weighted_orbit (F := fun _ _ => parabolicMap)
    (B := fun _ _ => verticalInverse) (z := fun _ _ => 0) (s := id) hA gap
    (fun _ => measurable_const)
    (fun _ _ hu => (hu.fst.div_const 4).prodMk
      ((hu.snd.div_const 2).add ((hu.fst.pow_const 2).div_const 16)))
    (fun _ _ hu => hu.const_mul 2) (by intros; simp [parabolicMap])
    (fun _ _ _ => fun _ _ h => mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) h)
    (by intros; norm_num [verticalInverse, norm_smul, ContinuousLinearMap.norm_id])
    (fun _ _ => parabolic_step) measurable_id (by simp [Real.norm_eq_abs])
  refine ⟨fun s => w s 0, fun x hx => ?_⟩
  have hs : |x.1| ≤ 1 := by
    have h := hx 0
    rw [Function.iterate_zero_apply, dist_zero_right, Prod.norm_def,
      Real.norm_eq_abs, pow_zero] at h
    exact (le_max_left _ _).trans h
  let v (n : ℕ) := (scale (-Real.log 3) n)⁻¹ • parabolicMap^[n] x
  have hv (n : ℕ) : ‖v n‖ ≤ 1 := by
    unfold v
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (scale_pos _ _).le),
      inv_mul_le_iff₀ (scale_pos _ _), mul_one, third_scale, ← dist_zero_right]
    exact hx n
  have hzero : v 0 = x := by simp [v, scale]
  have he (n : ℕ) : offset (Real.log 3) n 0 (v n) = parabolicMap^[n] x := by
    unfold v
    rw [offset, zero_add, smul_inv_smul₀ (scale_pos _ _).ne']
  have h := (hw x.1 hs).2.2.2 v hv (by rw [hzero]; rfl) (fun n => by
    rw [he, he, Function.iterate_succ_apply'])
  exact ⟨hs, hzero.symm.trans (congrFun h 0)⟩

private theorem parabolic_bound (s : ℝ) (hs : |s| ≤ 1) (n : ℕ) :
    dist (parabolicMap^[n] (s, -s ^ 2 / 7)) 0 ≤ (1 / 3 : ℝ) ^ n := by
  let t (k : ℕ) := (1 / 4 : ℝ) ^ k * s
  have he (k : ℕ) : parabolicMap^[k] (s, -s ^ 2 / 7) = (t k, -(t k) ^ 2 / 7) := by
    induction k with
    | zero => simp [t]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [parabolicMap, t, pow_succ, Prod.mk.injEq]
      constructor <;> ring
  have ht : |t n| ≤ (1 / 3 : ℝ) ^ n := by
    unfold t
    rw [abs_mul, abs_of_pos (by positivity : 0 < (1 / 4 : ℝ) ^ n)]
    exact (mul_le_of_le_one_right (by positivity) hs).trans
      (pow_le_pow_left₀ (by norm_num) (by norm_num) n)
  have ht₁ := ht.trans (pow_le_one₀ (by norm_num) (by norm_num))
  rw [he, dist_zero_right, Prod.norm_def, max_le_iff]
  refine ⟨ht, ?_⟩
  change ‖-(t n) ^ 2 / 7‖ ≤ _
  rw [Real.norm_eq_abs, abs_div, abs_neg, abs_sq, abs_of_pos (by norm_num : (0 : ℝ) < 7),
    ← sq_abs, pow_two]
  linarith only [mul_le_of_le_one_left (abs_nonneg (t n)) ht₁, ht, abs_nonneg (t n)]

/-- Points following the zero orbit within `3^(-n)` for every `n`
form exactly the segment of the invariant parabola over `[-1, 1]`. -/
theorem parabolic_graph (x : ℝ × ℝ) :
    (∀ n : ℕ, dist (parabolicMap^[n] x) 0 ≤ (1 / 3 : ℝ) ^ n) ↔
      |x.1| ≤ 1 ∧ x.2 = -x.1 ^ 2 / 7 := by
  constructor
  · intro hx
    obtain ⟨p, hp⟩ := parabolic_unique
    obtain ⟨hs, he⟩ := hp x hx
    exact ⟨hs, congrArg Prod.snd (he.trans (hp _ (parabolic_bound x.1 hs)).2.symm)⟩
  · rcases x with ⟨s, v⟩
    rintro ⟨hs, hv⟩
    change v = -s ^ 2 / 7 at hv
    subst v
    exact parabolic_bound s hs

end LedrappierYoung
