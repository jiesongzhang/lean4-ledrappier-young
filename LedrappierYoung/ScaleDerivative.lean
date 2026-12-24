import LedrappierYoung.AmbientDerivative

/-!
# Uniform rescaling of coordinate derivatives

Translate both charts to the origin and multiply the two coordinate systems
by the same factor. The scales cancel in the derivative at the centre.
-/

open Metric Set

namespace LedrappierYoung

theorem scale_derivative {X V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a : X → V} {g : X → V → V} {L : X → V →L[ℝ] V} {c r C α : ℝ}
    (hα : 0 < α) (hc : 0 < c) (hr : c * 3 ≤ r) (h : ∀ x, HasFDerivAt (g x) (L x) (a x))
    (hb : ∀ x, ∀ y ∈ closedBall (a x) r, DifferentiableAt ℝ (g x) y ∧
      ‖fderiv ℝ (g x) y - fderiv ℝ (g x) (a x)‖ ≤ C * dist y (a x) ^ α) :
    AmbientDerivative univ (fun x v => c⁻¹ • (g x (a x + c • v) - g x (a x)))
      L (max 1 (C * c ^ α)) α := by
  have hm (x : X) (v : V) (hv : v ∈ closedBall (0 : V) 3) :
      a x + c • v ∈ closedBall (a x) r := by
    rw [mem_closedBall, dist_self_add_left, norm_smul, Real.norm_of_nonneg hc.le]
    rw [mem_closedBall, dist_zero_right] at hv
    exact (mul_le_mul_of_nonneg_left hv hc.le).trans hr
  have hd (x : X) (v : V) (hv : v ∈ closedBall (0 : V) 3) :
      HasFDerivAt (fun w => c⁻¹ • (g x (a x + c • w) - g x (a x)))
        (fderiv ℝ (g x) (a x + c • v)) v := by
    have hin : HasFDerivAt (fun w => a x + c • w) (c • ContinuousLinearMap.id ℝ V) v :=
      ((hasFDerivAt_id (𝕜 := ℝ) v).const_smul c).const_add (a x)
    have hout := (hb x _ (hm x v hv)).1.hasFDerivAt
    apply (((hout.comp v hin).sub_const (g x (a x))).const_smul c⁻¹).congr_fderiv
    ext w
    simp [inv_smul_smul₀ hc.ne']
  refine ⟨le_max_left _ _, hα, fun x _ v hv => (hd x v hv).differentiableAt, ?_, ?_⟩
  · intro x _
    apply (hd x 0 (mem_closedBall_self (by norm_num))).congr_fderiv
    rw [smul_zero, add_zero, (h x).fderiv]
  · intro x _ v hv
    rw [(hd x v hv).fderiv, (hd x 0 (mem_closedBall_self (by norm_num))).fderiv,
      smul_zero, add_zero, dist_zero_right]
    apply (hb x _ (hm x v hv)).2.trans
    rw [dist_self_add_left, norm_smul, Real.norm_of_nonneg hc.le,
      Real.mul_rpow hc.le (norm_nonneg _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) _)

end LedrappierYoung
