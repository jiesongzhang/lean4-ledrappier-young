import LedrappierYoung.MovingGrid
import InvariantGraphs.Partitions
import SmoothDynamics.FastLeaves

/-!
# An exponential grid along the past

At time `n` the chart coordinates are magnified by `exp (2 b n)`.
A common digit sequence forces backward contraction faster than `b`.
A suitable translation preserves the digits under small perturbations
measured with the stronger rate `3 b`.
-/

open MeasureTheory Filter InvariantGraphs SmoothDynamics.FastLeaves
open scoped NNReal

namespace LedrappierYoung

private theorem exponential_grid_digit {a b w t : ℝ} (hw : 0 < w)
    (he : ⌊w * a - t⌋ = ⌊w * b - t⌋) : dist a b ≤ 1 / w := by
  have h := Int.floor_eq_iff.mp he
  rw [Real.dist_eq, le_div_iff₀ hw, ← abs_of_pos hw, ← abs_mul, abs_le]
  constructor <;>
    linarith only [h.1, h.2, Int.floor_le (w * b - t), Int.lt_floor_add_one (w * b - t)]

/-- One measurable partition works for almost every centre. Its atoms lie in
the fast leaves and contain relative neighborhoods for the faster rate. -/
theorem exponential_grid {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (T : X ≃ᵐ X)
    {m : ℕ} {π : X → Fin m → ℝ} {K J : ℝ≥0}
    (hπ : LipschitzWith K π) (hj : AntilipschitzWith J π) {b : ℝ} (hb : 0 < b) :
    ∃ Q : Label X, ∀ᵐ x ∂μ, (∀ y, Q.l x = Q.l y → y ∈ leaf T.toEquiv b x) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ y : X, (∀ n : ℕ,
        dist (T.symm^[n] x) (T.symm^[n] y) ≤ δ * scale (-(3*b)) n) → Q.l x = Q.l y := by
  let g (n : ℕ) (x : X) (j : Fin m) := scale (2*b) n * π (T.symm^[n] x) j
  have hg (n : ℕ) : Measurable (g n) := Measurable.of_eval fun j =>
    (measurable_const (a := scale (2*b) n)).mul
      ((hπ.continuous.measurable.comp (T.symm.measurable.iterate n)).eval (a := j))
  obtain ⟨t, ht⟩ := Recurrent.moving_grid_cut (μ := μ) hg hb
  let l (x : X) (n : ℕ) (j : Fin m) := ⌊g n x j - t⌋
  have hl : Measurable l := Measurable.of_eval fun n => Measurable.of_eval fun j =>
    (((hg n).eval (a := j)).sub_const t).floor
  refine ⟨⟨ℕ → Fin m → ℤ, inferInstance, inferInstance, l, hl⟩, ?_⟩
  filter_upwards [ht] with x hx
  constructor
  · intro y hy
    change l x = l y at hy
    refine mem_iff_exp_bound.mpr ⟨2*b, by linarith, J, J.coe_nonneg, ?_⟩
    filter_upwards with n
    have hd : dist (π (T.symm^[n] x)) (π (T.symm^[n] y)) ≤ 1 / scale (2*b) n := by
      refine (dist_pi_le_iff (one_div_pos.mpr (scale_pos (2*b) n)).le).mpr fun j => ?_
      exact exponential_grid_digit (t := t) (scale_pos (2*b) n) (congrFun (congrFun hy n) j)
    have he : 1 / scale (2*b) n = Real.exp (-(2*b) * (n : ℝ)) := by
      rw [one_div, scale, ← Real.exp_neg]
      congr 1
      ring
    exact (hj.le_mul_dist _ _).trans (mul_le_mul_of_nonneg_left (hd.trans_eq he) J.coe_nonneg)
  · obtain ⟨C, hC, hcut⟩ := hx
    let δ := C / ((K : ℝ) + 1)
    have hδ : 0 < δ := by unfold δ; positivity
    have hk : (K : ℝ) * δ < C := by
      calc
        _ < ((K : ℝ) + 1) * δ := mul_lt_mul_of_pos_right (lt_add_one _) hδ
        _ = C := mul_div_cancel₀ _ (by positivity : (K : ℝ) + 1 ≠ 0)
    refine ⟨δ, hδ, fun y hy => ?_⟩
    change l x = l y
    funext n j
    apply hcut n j (g n y j)
    unfold g
    rw [← mul_sub, abs_mul, abs_of_pos (scale_pos _ _), abs_sub_comm, ← Real.dist_eq]
    have hd := (dist_le_pi_dist (π (T.symm^[n] x)) (π (T.symm^[n] y)) j).trans
      (hπ.dist_le_mul_of_le (hy n))
    refine (mul_le_mul_of_nonneg_left hd (scale_pos (2*b) n).le).trans_lt ?_
    have he : scale (2*b) n * scale (-(3*b)) n = scale (-b) n := by
      rw [scale, scale, scale, ← Real.exp_add]
      congr 1
      ring
    rw [← mul_assoc (K : ℝ), mul_left_comm, he]
    exact mul_lt_mul_of_pos_right hk (scale_pos _ _)

end LedrappierYoung
