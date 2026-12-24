import LedrappierYoung.AmbientDerivative

/-!
# Uniform first-order approximation in ambient coordinates

The Hölder bound at the origin controls the error on a fixed ball,
independently of the centre or of any choice of splitting.
-/

open Metric

namespace LedrappierYoung

variable {X V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : Set X} {f : X → V → V} {G : X → V →L[ℝ] V} {M α : ℝ}

/-- The linearization error is at most `ε` times the length of the
input chord on one common radius for all centres in `U`. -/
theorem AmbientDerivative.remainder (F : AmbientDerivative U f G M α)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ U, ∀ v : V, ‖v‖ ≤ r →
      ‖f x v - f x 0 - G x v‖ ≤ ε * ‖v‖ := by
  have hm : 0 < M := zero_lt_one.trans_le F.size
  let r := min 3 ((ε / M) ^ α⁻¹)
  have hr : 0 < r := lt_min (by norm_num) (Real.rpow_pos_of_pos (div_pos hε hm) _)
  have hs : closedBall (0 : V) r ⊆ closedBall 0 3 :=
    closedBall_subset_closedBall (min_le_left _ _)
  refine ⟨r, hr, fun x hx v hv => ?_⟩
  have herr (w : V) (hw : w ∈ closedBall (0 : V) r) :
      ‖fderiv ℝ (f x) w - G x‖ ≤ ε := by
    rw [← (F.linear x hx).fderiv]
    refine (F.holder x hx w (hs hw)).trans ?_
    have hd := (mem_closedBall.mp hw).trans (min_le_right _ _)
    refine (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg hd F.exponent.le) hm.le).trans_eq ?_
    rw [Real.rpow_inv_rpow (div_pos hε hm).le F.exponent.ne', mul_div_cancel₀ _ hm.ne']
  have h := (convex_closedBall (0 : V) r).norm_image_sub_le_of_norm_fderiv_le'
    (fun w hw => F.diff x hx w (hs hw)) herr (mem_closedBall_self hr.le)
    (show v ∈ closedBall (0 : V) r by rwa [mem_closedBall, dist_zero_right])
  simpa only [sub_zero] using h

end LedrappierYoung
