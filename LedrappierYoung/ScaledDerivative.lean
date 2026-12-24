import LedrappierYoung.FrameDerivative

/-!
# Derivatives on a fixed ball in rescaled charts

The inverse input frame takes the ball of radius four into the original
ball of radius `r`. Its contraction also offsets the expansion of the
output frame in the operator norm of the derivative error.
-/

open Metric

namespace LedrappierYoung

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P Q : E ≃L[ℝ] E} {L : E →L[ℝ] E} {F : E → E} {r K M α ε : ℝ}

/-- Only the product of the two operator norms enters the error bound. -/
theorem framedLinear_sub_norm_le_of_prod
    (h : ‖Q.toContinuousLinearMap‖ * ‖P.symm.toContinuousLinearMap‖ ≤ K) (A B : E →L[ℝ] E) :
    ‖framedLinear P Q A - framedLinear P Q B‖ ≤ K * ‖A - B‖ := by
  unfold framedLinear
  rw [← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.sub_comp]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)).trans ?_)
  rw [mul_comm ‖A - B‖, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

/-- The Hölder estimate on the original unit ball gives derivative error
at most `ε` on the entire rescaled ball of radius four. -/
theorem scaled_derivative (hr : 0 < r) (hr' : r ≤ 1)
    (hP : ‖P.symm.toContinuousLinearMap‖ ≤ r / 4)
    (hQ : ‖Q.toContinuousLinearMap‖ * (r / 4) ≤ K)
    (hF : ∀ x ∈ closedBall (0 : E) 1, DifferentiableAt ℝ F x) (h0 : HasFDerivAt F L 0)
    (hM : 0 ≤ M) (hα : 0 < α)
    (hh : ∀ x ∈ closedBall (0 : E) 1, ‖fderiv ℝ F x - fderiv ℝ F 0‖ ≤ M * dist x 0 ^ α)
    (he : K * M * r ^ α ≤ ε) :
    (∀ u ∈ closedBall (0 : E) 4, DifferentiableAt ℝ (framedMap P Q F) u) ∧
      ∀ u ∈ closedBall (0 : E) 4, ‖fderiv ℝ (framedMap P Q F) u - framedLinear P Q L‖ ≤ ε := by
  have hs (u : E) (hu : u ∈ closedBall (0 : E) 4) : dist (P.symm u) 0 ≤ r := by
    rw [mem_closedBall, dist_zero_right] at hu
    rw [dist_zero_right]
    exact (P.symm.toContinuousLinearMap.le_opNorm u).trans
      ((mul_le_mul hP hu (norm_nonneg u) (by positivity)).trans_eq (by ring))
  have hm (u : E) (hu : u ∈ closedBall (0 : E) 4) : P.symm u ∈ closedBall (0 : E) 1 :=
    mem_closedBall.mpr ((hs u hu).trans hr')
  have hd (u : E) (hu : u ∈ closedBall (0 : E) 4) :=
    framed_hasFDerivAt P Q (hF _ (hm u hu)).hasFDerivAt
  refine ⟨fun u hu => (hd u hu).differentiableAt, fun u hu => ?_⟩
  rw [(hd u hu).fderiv, ← h0.fderiv]
  have hprod := (mul_le_mul_of_nonneg_left hP (norm_nonneg _)).trans hQ
  refine (framedLinear_sub_norm_le_of_prod hprod _ _).trans ?_
  rw [mul_assoc] at he
  exact (mul_le_mul_of_nonneg_left ((hh _ (hm u hu)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg (hs u hu) hα.le) hM))
      ((mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans hprod)).trans he

end LedrappierYoung
