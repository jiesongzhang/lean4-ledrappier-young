import LedrappierYoung.ExponentialGrid
import LedrappierYoung.DoubleGrid

/-!
# Increasing grids with exponential resolution

Record the exponential grid at every predecessor as well as at the
centre. Dropping the newest row recovers the previous label. The extra
rows use coarser resolutions at each fixed time in the past.
-/

open MeasureTheory Filter InvariantGraphs SmoothDynamics.FastLeaves
open scoped NNReal

namespace LedrappierYoung

/-- An increasing measurable partition whose atoms lie inside fast leaves
and contain neighborhoods for the stronger backward contraction rate. -/
theorem increasing_grid {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (T : X ≃ᵐ X)
    {m : ℕ} {π : X → Fin m → ℝ} {K J : ℝ≥0}
    (hπ : LipschitzWith K π) (hj : AntilipschitzWith J π) {b : ℝ} (hb : 0 < b) :
    ∃ Q : Label X, Q.alg ≤ MeasurableSpace.comap T Q.alg ∧
      ∀ᵐ x ∂μ, (∀ y, Q.l x = Q.l y → y ∈ leaf T.toEquiv b x) ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ y : X, (∀ n : ℕ,
          dist (T.symm^[n] x) (T.symm^[n] y) ≤ δ * scale (-(3*b)) n) → Q.l x = Q.l y := by
  let g (k n : ℕ) (x : X) (j : Fin m) := scale (2*b) n * π (T.symm^[k+n] x) j
  have hg (k n : ℕ) : Measurable (g k n) := Measurable.of_eval fun j =>
    (measurable_const (a := scale (2*b) n)).mul
      ((hπ.continuous.measurable.comp (T.symm.measurable.iterate (k+n))).eval (a := j))
  obtain ⟨t, ht⟩ := Recurrent.double_grid_cut (μ := μ) hg hb
  let l (x : X) (k n : ℕ) (j : Fin m) := ⌊g k n x j - t⌋
  have hl : Measurable l := Measurable.of_eval fun k => Measurable.of_eval fun n =>
    Measurable.of_eval fun j => (((hg k n).eval (a := j)).sub_const t).floor
  let Q : Label X := ⟨ℕ → ℕ → Fin m → ℤ, inferInstance, inferInstance, l, hl⟩
  refine ⟨Q, ?_, ?_⟩
  · let tail (z : ℕ → ℕ → Fin m → ℤ) (k : ℕ) := z (k+1)
    have hm : Measurable tail := Measurable.of_eval fun k => measurable_pi_apply (k+1)
    have he (x : X) : tail (l (T x)) = l x := by
      funext k n j
      unfold tail l g
      rw [show k+1+n = k+n+1 by omega, Function.iterate_succ_apply, T.symm_apply_apply]
    rintro _ ⟨S, hS, rfl⟩
    refine ⟨l ⁻¹' (tail ⁻¹' S), ⟨_, hm hS, rfl⟩, ?_⟩
    ext x
    change tail (l (T x)) ∈ S ↔ l x ∈ S
    rw [he]
  filter_upwards [ht] with x hx
  constructor
  · intro y hy
    change l x = l y at hy
    refine mem_iff_exp_bound.mpr ⟨2*b, by linarith, J, J.coe_nonneg, ?_⟩
    filter_upwards with n
    have hd : dist (π (T.symm^[n] x)) (π (T.symm^[n] y)) ≤ 1 / scale (2*b) n := by
      refine (dist_pi_le_iff (one_div_pos.mpr (scale_pos (2*b) n)).le).mpr fun j => ?_
      have h := congrFun (congrFun (congrFun hy 0) n) j
      simp only [l, g, Nat.zero_add] at h
      exact exponential_grid_digit (t := t) (scale_pos (2*b) n) h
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
    funext k n j
    apply hcut k n j (g k n y j)
    unfold g
    rw [← mul_sub, abs_mul, abs_of_pos (scale_pos _ _), abs_sub_comm, ← Real.dist_eq]
    have hd := (dist_le_pi_dist (π (T.symm^[k+n] x)) (π (T.symm^[k+n] y)) j).trans
      (hπ.dist_le_mul_of_le (hy (k+n)))
    have hm : scale (2*b) n ≤ scale (2*b) (k+n) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_left n k))
        (by positivity : (0 : ℝ) ≤ 2*b))
    refine (mul_le_mul hm hd dist_nonneg (scale_pos _ _).le).trans_lt ?_
    have he : scale (2*b) (k+n) * scale (-(3*b)) (k+n) = scale (-b) (k+n) := by
      rw [scale, scale, scale, ← Real.exp_add]
      congr 1
      ring
    rw [← mul_assoc (K : ℝ), mul_left_comm, he]
    exact mul_lt_mul_of_pos_right hk (scale_pos _ _)

end LedrappierYoung
