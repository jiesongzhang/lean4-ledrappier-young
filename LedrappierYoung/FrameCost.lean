import LedrappierYoung.FrameSelection

/-!
# Variation of adapted frame norms

Two-sided growth bounds in successive frames control the jump of the
logarithmic frame norm. Taking the maximum across blocks preserves the
largest jump bound, even if the largest block changes between steps.
-/

namespace LedrappierYoung

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The floor at one keeps the logarithm nonnegative even for a zero-dimensional block. -/
noncomputable def frameCost (P : E ≃L[ℝ] E) : ℝ := max 1 ‖P.toContinuousLinearMap‖

theorem one_le_frameCost (P : E ≃L[ℝ] E) : 1 ≤ frameCost P := le_max_left _ _

theorem frameCost_pos (P : E ≃L[ℝ] E) : 0 < frameCost P :=
  zero_lt_one.trans_le (one_le_frameCost _)

theorem norm_le_frameCost (P : E ≃L[ℝ] E) : ‖P.toContinuousLinearMap‖ ≤ frameCost P :=
  le_max_right _ _

theorem IndexedFrame.measurable_frameCost {X : Type} [MeasurableSpace X] {F : X → E ≃L[ℝ] E}
    (h : IndexedFrame F) : Measurable fun x => frameCost (F x) :=
  measurable_const.max h.norm

variable {A P Q : E ≃L[ℝ] E} {K c δ : ℝ}

private theorem frame_log_le (hk : 1 ≤ K) (hA : ‖A.toContinuousLinearMap‖ ≤ K)
    (hc : 0 ≤ c) (h : ∀ v, ‖Q v‖ ≤ Real.exp c * ‖P (A v)‖) :
    Real.log (frameCost Q) - Real.log (frameCost P) ≤ c + Real.log K := by
  have hk₀ := zero_lt_one.trans_le hk
  have hp := frameCost_pos P
  have hcost : frameCost Q ≤ Real.exp c * K * frameCost P := by
    refine max_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (Real.one_le_exp hc) hk) (one_le_frameCost P)) ?_
    refine Q.toContinuousLinearMap.opNorm_le_bound (by positivity) fun v => ?_
    have ha := (A.toContinuousLinearMap.le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hA (norm_nonneg v))
    have hv := (P.toContinuousLinearMap.le_opNorm (A v)).trans
      (mul_le_mul (norm_le_frameCost P) ha (norm_nonneg _) hp.le)
    exact ((h v).trans (mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le)).trans_eq (by ring)
  have hl := Real.log_le_log (frameCost_pos Q) hcost
  rw [Real.log_mul (by positivity) hp.ne', Real.log_mul (Real.exp_pos _).ne' hk₀.ne',
    Real.log_exp] at hl
  exact sub_le_iff_le_add.mpr hl

/-- Compare the two frames in opposite directions using the map and its inverse. -/
theorem frame_log_jump (hk : 1 ≤ K) (hA : ‖A.toContinuousLinearMap‖ ≤ K)
    (hI : ‖A.symm.toContinuousLinearMap‖ ≤ K) (hd : 0 < δ)
    (h : ∀ v, Real.exp (c - δ) * ‖P v‖ ≤ ‖Q (A v)‖ ∧
      ‖Q (A v)‖ ≤ Real.exp (c + δ) * ‖P v‖) :
    |Real.log (frameCost Q) - Real.log (frameCost P)| ≤ |c| + δ + Real.log K := by
  have hc := add_nonneg (abs_nonneg c) hd.le
  rw [abs_sub_le_iff]
  constructor
  · refine frame_log_le hk hI hc fun v => ?_
    have he := (h (A.symm v)).2
    rw [A.apply_symm_apply] at he
    exact he.trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (add_le_add (le_abs_self c) le_rfl)) (norm_nonneg _))
  · refine frame_log_le hk hA hc fun v => ?_
    have he := (le_inv_mul_iff₀ (Real.exp_pos (c - δ))).mpr (h v).1
    rw [← Real.exp_neg] at he
    exact he.trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by linarith only [neg_le_abs c])) (norm_nonneg _))

private theorem log_max_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.log (max a b) = max (Real.log a) (Real.log b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (Real.log_le_log ha h)]
  · rw [max_eq_left h, max_eq_left (Real.log_le_log hb h)]

variable {W U : Type} [NormedAddCommGroup W] [NormedAddCommGroup U]
    [NormedSpace ℝ W] [NormedSpace ℝ U]

/-- The joint frame cost of three blocks obeys the largest component jump bound. -/
theorem frame_log_jump_max {P' Q' : W ≃L[ℝ] W} {P'' Q'' : U ≃L[ℝ] U} {d e f : ℝ}
    (h : |Real.log (frameCost Q) - Real.log (frameCost P)| ≤ d)
    (h' : |Real.log (frameCost Q') - Real.log (frameCost P')| ≤ e)
    (h'' : |Real.log (frameCost Q'') - Real.log (frameCost P'')| ≤ f) :
    |Real.log (max (frameCost Q) (max (frameCost Q') (frameCost Q''))) -
      Real.log (max (frameCost P) (max (frameCost P') (frameCost P'')))| ≤ max d (max e f) := by
  have hmax {a b : ℝ} (ha : 0 < a) : 0 < max a b := ha.trans_le (le_max_left _ _)
  rw [log_max_of_pos (frameCost_pos Q) (hmax (frameCost_pos Q')),
    log_max_of_pos (frameCost_pos P) (hmax (frameCost_pos P')),
    log_max_of_pos (frameCost_pos Q') (frameCost_pos Q''),
    log_max_of_pos (frameCost_pos P') (frameCost_pos P'')]
  exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le_max h
    ((abs_max_sub_max_le_max _ _ _ _).trans (max_le_max h' h'')))

end LedrappierYoung
