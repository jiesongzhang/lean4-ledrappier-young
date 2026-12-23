import LedrappierYoung.CodeBound

/-!
# Finite grids for transverse coordinates

At scale `exp (-n * r)`, record the integer part of each rescaled
coordinate in the cube `[-1, 1]^m`. The resulting block has at most
`(3 * exp (n * r)) ^ m` symbols. In the sup metric, its cells have
diameter at most the prescribed scale, independently of the dimension.
-/

open Filter SmoothDynamics.GrowthTransport

namespace LedrappierYoung

private theorem grid_rate (r : ℝ) (m : ℕ) :
    HasRate (fun n : ℕ => (3 * Real.exp (n * r)) ^ m) (r * m) := by
  have hexp : HasRate (fun n : ℕ => Real.exp (n * r)) r := by
    refine ⟨.of_forall fun _ => Real.exp_pos _, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Real.log_exp, inv_mul_cancel_left₀ (Nat.cast_pos.mpr hn).ne']
  have h := (hasRate_const (show (0 : ℝ) < 3 by norm_num)).mul hexp
  rw [zero_add] at h
  induction m with
  | zero => simpa using hasRate_const (show (0 : ℝ) < 1 by norm_num)
  | succ m ih => simpa only [pow_succ, Nat.cast_succ, mul_add, mul_one] using ih.mul h

private theorem grid_dist {a b w : ℝ} (ha : -1 ≤ a) (hb : -1 ≤ b) (hw : 0 < w)
    (he : ⌊(a + 1) * w⌋₊ = ⌊(b + 1) * w⌋₊) : |a - b| ≤ w⁻¹ := by
  have h₁ := Nat.floor_le (mul_nonneg (show 0 ≤ a + 1 by linarith) hw.le)
  have h₂ := Nat.floor_le (mul_nonneg (show 0 ≤ b + 1 by linarith) hw.le)
  have h₃ := Nat.lt_floor_add_one ((a + 1) * w)
  have h₄ := Nat.lt_floor_add_one ((b + 1) * w)
  rw [he] at h₁ h₃
  rw [inv_eq_one_div, le_div_iff₀ hw, ← abs_of_pos hw, ← abs_mul, abs_le]
  constructor <;> linarith only [h₁, h₂, h₃, h₄]

/-- A measurable map to the unit ball in `m` transverse coordinates admits
finite codes at rate `r * m` whose cells resolve the map to scale `exp (-n * r)`. -/
theorem exists_transverse_grid {X : Type} [MeasurableSpace X] {m : ℕ} {π : X → Fin m → ℝ}
    (hp : Measurable π) (hb : ∀ x, ‖π x‖ ≤ 1) {r : ℝ} (hr : 0 < r) :
    ∃ Q : ℕ → Block X, Block.Budget Q (r * m) ∧
      ∀ (n : ℕ) (x y : X), (Q n).read x = (Q n).read y →
        dist (π x) (π y) ≤ Real.exp (-(n : ℝ) * r) := by
  let w (n : ℕ) := Real.exp (n * r)
  have hw (n : ℕ) : 0 < w n := Real.exp_pos _
  have hb' (x : X) (i : Fin m) : -1 ≤ π x i ∧ π x i ≤ 1 := by
    rw [← abs_le, ← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ i).trans (hb x)
  let N (n : ℕ) := ⌊2 * w n⌋₊ + 1
  let q (n : ℕ) (x : X) (i : Fin m) : Fin (N n) :=
    ⟨⌊(π x i + 1) * w n⌋₊, Nat.lt_succ_of_le (Nat.floor_mono
      (mul_le_mul_of_nonneg_right (by linarith only [(hb' x i).2]) (hw n).le))⟩
  have hq (n : ℕ) : Measurable (q n) := by
    have emb : MeasurableEmbedding (@Fin.val (N n)) :=
      ⟨Fin.val_injective, measurable_of_countable _, fun _ _ => (Set.to_countable _).measurableSet⟩
    refine Measurable.of_eval fun i => emb.measurable_comp_iff.mp ?_
    exact (((hp.eval (a := i)).add_const 1).mul_const (w n)).nat_floor
  let Q (n : ℕ) : Block X :=
    ⟨Fin m → Fin (N n), inferInstance, inferInstance, inferInstance, q n, hq n⟩
  refine ⟨Q, ⟨_, grid_rate r m, .of_forall fun n => ?_⟩, ?_⟩
  · change (Fintype.card (Fin m → Fin (N n)) : ℝ) ≤ (3 * w n) ^ m
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
    apply pow_le_pow_left₀ (by positivity)
    have h₁ : 1 ≤ w n := Real.one_le_exp (by positivity)
    unfold N
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [h₁, Nat.floor_le (show 0 ≤ 2 * w n by linarith)]
  · intro n x y hxy
    change q n x = q n y at hxy
    rw [dist_eq_norm, neg_mul, Real.exp_neg]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    rw [Pi.sub_apply, Real.norm_eq_abs]
    exact grid_dist (hb' x i).1 (hb' y i).1 (hw n) (Fin.ext_iff.mp (congrFun hxy i))

end LedrappierYoung
