import LedrappierYoung.AmbientDerivative

/-!
# A full-dimensional contracting neighbourhood in adapted coordinates

We keep the original chart radius small enough to control the nonlinear
remainder after applying the next frame. Its slow variation allows
contraction to persist along the entire orbit.
-/

open MeasureTheory Metric Set

namespace LedrappierYoung

variable {X V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : X → V → V} {L P : X → V ≃L[ℝ] V} {M α c σ K δ η ε : ℝ}
    {U Y : Set X} {T : X ≃ X}

theorem AmbientDerivative.radial_error
    (F : AmbientDerivative univ f (fun x => (L x).toContinuousLinearMap) M α)
    (hzero : ∀ x, f x 0 = 0) {r : ℝ} (hr : 0 < r) (hs : r ≤ 1)
    (x : X) (v : V) (hv : ‖v‖ ≤ r) :
    ‖f x v - L x v‖ ≤ M * r ^ α * ‖v‖ := by
  have hsub : closedBall (0 : V) r ⊆ closedBall 0 3 :=
    closedBall_subset_closedBall (hs.trans (by norm_num))
  have he (w : V) (hw : w ∈ closedBall (0 : V) r) :
      ‖fderiv ℝ (f x) w - (L x).toContinuousLinearMap‖ ≤ M * r ^ α := by
    rw [← (F.linear x (mem_univ _)).fderiv]
    exact (F.holder x (mem_univ _) _ (hsub hw)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg (mem_closedBall.mp hw)
        F.exponent.le) (zero_le_one.trans F.size))
  have h := (convex_closedBall (0 : V) r).norm_image_sub_le_of_norm_fderiv_le'
    (fun w hw => F.diff x (mem_univ _) w (hsub hw)) he (mem_closedBall_self hr.le)
    (show v ∈ closedBall (0 : V) r by rwa [mem_closedBall, dist_zero_right])
  simpa only [hzero, sub_zero, ContinuousLinearEquiv.coe_coe] using h

variable [MeasurableSpace X] {μ : Measure X} {ρ : X → ℝ}

theorem BlockFrame.dominates (H : BlockFrame T U L P c δ)
    {x : X} (hx : x ∈ U) (v : V) : ‖v‖ ≤ ‖P x v‖ := by
  have h := (P x).symm.toContinuousLinearMap.le_of_opNorm_le (H.inverse x hx) (P x v)
  simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply, one_mul] using h

theorem BlockFrame.contract (H : BlockFrame T U L P c δ)
    (F : AmbientDerivative univ f (fun x => (L x).toContinuousLinearMap) M α)
    (hzero : ∀ x, f x 0 = 0) (S : RegularScale μ T Y (fun x => frameCost (P x)) ρ M α ε η)
    (hY : Y ⊆ U) (hη : 0 < η) (he : 0 < ε) (hs : ε + Real.exp (c+δ) ≤ Real.exp (-η))
    {x : X} (hx : x ∈ Y) (v : V) (hv : ‖P x v‖ ≤ ρ x) :
    ‖P (T.symm x) (f x v)‖ ≤ Real.exp (-η) * ‖P x v‖ := by
  have hv' := H.dominates (hY hx) v
  have herr := F.radial_error hzero (S.pos x) (S.small x) x v (hv'.trans hv)
  have hmul : frameCost (P (T.symm x)) * (M * ρ x ^ α) ≤ ε := by
    rw [← mul_assoc]
    refine le_trans ?_ (S.error x hx)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (frameCost_pos _).le (Real.one_le_exp hη.le))
      (zero_le_one.trans F.size)) (Real.rpow_nonneg (S.pos x).le _)
  have he' : ‖P (T.symm x) (f x v) - P (T.symm x) (L x v)‖ ≤ ε * ‖P x v‖ := by
    rw [← map_sub]
    refine ((P (T.symm x)).toContinuousLinearMap.le_of_opNorm_le
      (norm_le_frameCost _) _).trans ?_
    refine (mul_le_mul_of_nonneg_left herr (frameCost_pos _).le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul hmul hv' (norm_nonneg _) he.le
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add he' (H.step x (hY hx) v).2).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right hs (norm_nonneg _)

end LedrappierYoung
