import LedrappierYoung.ChartDerivative

/-!
# Derivative estimates under linear coordinate changes

If the input frame has a nonexpanding inverse, the working ball stays
inside the original chart. The output frame contributes its operator norm
to the Hölder error. The maximum product norm preserves the component bounds.
-/

open Metric

namespace LedrappierYoung

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Express a map in the input frame `P` and output frame `Q`. -/
noncomputable def framedMap (P Q : E ≃L[ℝ] E) (F : E → E) (u : E) : E :=
  Q (F (P.symm u))

/-- Change the input and output frames of a linear map. -/
noncomputable def framedLinear (P Q : E ≃L[ℝ] E) (L : E →L[ℝ] E) : E →L[ℝ] E :=
  Q.toContinuousLinearMap.comp (L.comp P.symm.toContinuousLinearMap)

variable {P Q : E ≃L[ℝ] E} {L : E →L[ℝ] E} {F : E → E} {K M α ρ ε : ℝ}

/-- The chart derivative is the derivative in the two linear frames. -/
theorem framed_hasFDerivAt (P Q : E ≃L[ℝ] E) {u : E} (hF : HasFDerivAt F L (P.symm u)) :
    HasFDerivAt (framedMap P Q F) (framedLinear P Q L) u :=
  Q.hasFDerivAt.comp u (hF.comp u P.symm.hasFDerivAt)

/-- With a nonexpanding inverse input frame only the output frame
can amplify the variation of the derivative. -/
theorem framedLinear_sub_norm_le (hP : ‖P.symm.toContinuousLinearMap‖ ≤ 1)
    (hQ : ‖Q.toContinuousLinearMap‖ ≤ K) (A B : E →L[ℝ] E) :
    ‖framedLinear P Q A - framedLinear P Q B‖ ≤ K * ‖A - B‖ := by
  unfold framedLinear
  rw [← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.sub_comp]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hQ ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) hP)) (norm_nonneg _) ((norm_nonneg _).trans hQ))

/-- Transfer a Hölder derivative estimate at the origin to the working
ball. A scale satisfying `K * M * ρ ^ α ≤ ε` suffices for error `ε`. -/
theorem framed_derivative (hP : ‖P.symm.toContinuousLinearMap‖ ≤ 1)
    (hQ : ‖Q.toContinuousLinearMap‖ ≤ K)
    (hF : ∀ x ∈ closedBall (0 : E) 1, DifferentiableAt ℝ F x) (h0 : HasFDerivAt F L 0)
    (hM : 0 ≤ M) (hα : 0 < α)
    (hh : ∀ x ∈ closedBall (0 : E) 1, ‖fderiv ℝ F x - fderiv ℝ F 0‖ ≤ M * dist x 0 ^ α)
    (hρ : ρ ≤ 1) (he : K * M * ρ ^ α ≤ ε) :
    (∀ u ∈ closedBall (0 : E) ρ, DifferentiableAt ℝ (framedMap P Q F) u) ∧
      ∀ u ∈ closedBall (0 : E) ρ, ‖fderiv ℝ (framedMap P Q F) u - framedLinear P Q L‖ ≤ ε := by
  have hs (u : E) (hu : u ∈ closedBall (0 : E) ρ) : dist (P.symm u) 0 ≤ ρ := by
    rw [mem_closedBall, dist_zero_right] at hu
    rw [dist_zero_right]
    exact (P.symm.toContinuousLinearMap.le_opNorm u).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hP).trans hu)
  have hm (u : E) (hu : u ∈ closedBall (0 : E) ρ) : P.symm u ∈ closedBall (0 : E) 1 :=
    mem_closedBall.mpr ((hs u hu).trans hρ)
  have hd (u : E) (hu : u ∈ closedBall (0 : E) ρ) :=
    framed_hasFDerivAt P Q (hF _ (hm u hu)).hasFDerivAt
  refine ⟨fun u hu => (hd u hu).differentiableAt, fun u hu => ?_⟩
  rw [(hd u hu).fderiv, ← h0.fderiv]
  refine (framedLinear_sub_norm_le hP hQ _ _).trans ?_
  rw [mul_assoc] at he
  exact (mul_le_mul_of_nonneg_left ((hh _ (hm u hu)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg (hs u hu) hα.le) hM))
      ((norm_nonneg _).trans hQ)).trans he

variable {S W U : Type} [NormedAddCommGroup S] [NormedAddCommGroup W] [NormedAddCommGroup U]
    [NormedSpace ℝ S] [NormedSpace ℝ W] [NormedSpace ℝ U]

/-- Changing each frame separately keeps the three-block operator diagonal. -/
theorem framedLinear_prodMap (p : S ≃L[ℝ] S) (p' : W ≃L[ℝ] W) (p'' : U ≃L[ℝ] U)
    (q : S ≃L[ℝ] S) (q' : W ≃L[ℝ] W) (q'' : U ≃L[ℝ] U)
    (A : S ≃L[ℝ] S) (D : W ≃L[ℝ] W) (H : U ≃L[ℝ] U) :
    framedLinear (p.prodCongr (p'.prodCongr p'')) (q.prodCongr (q'.prodCongr q''))
      (A.toContinuousLinearMap.prodMap (D.toContinuousLinearMap.prodMap H.toContinuousLinearMap)) =
      (p.symm.trans (A.trans q)).toContinuousLinearMap.prodMap
        ((p'.symm.trans (D.trans q')).toContinuousLinearMap.prodMap
          (p''.symm.trans (H.trans q'')).toContinuousLinearMap) := by
  apply ContinuousLinearMap.ext
  intro x
  rfl

private theorem pair_norm_le {p : S ≃L[ℝ] S} {q : W ≃L[ℝ] W}
    (hp : ‖p.toContinuousLinearMap‖ ≤ K) (hq : ‖q.toContinuousLinearMap‖ ≤ K) :
    ‖(p.prodCongr q).toContinuousLinearMap‖ ≤ K := by
  have hk := (norm_nonneg _).trans hp
  refine ContinuousLinearMap.opNorm_le_bound _ hk fun x => ?_
  rw [Prod.norm_def ((p.prodCongr q).toContinuousLinearMap x)]
  exact max_le ((p.toContinuousLinearMap.le_opNorm x.1).trans
    (mul_le_mul hp (norm_fst_le x) (norm_nonneg _) hk))
    ((q.toContinuousLinearMap.le_opNorm x.2).trans
      (mul_le_mul hq (norm_snd_le x) (norm_nonneg _) hk))

variable {p : S ≃L[ℝ] S} {p' : W ≃L[ℝ] W} {p'' : U ≃L[ℝ] U}

/-- A common bound for the three frames bounds their product. -/
theorem prodCongr3_norm_le (hp : ‖p.toContinuousLinearMap‖ ≤ K)
    (hp' : ‖p'.toContinuousLinearMap‖ ≤ K) (hp'' : ‖p''.toContinuousLinearMap‖ ≤ K) :
    ‖(p.prodCongr (p'.prodCongr p'')).toContinuousLinearMap‖ ≤ K :=
  pair_norm_le hp (pair_norm_le hp' hp'')

/-- A common bound for the inverse frames bounds the inverse product. -/
theorem prodCongr3_symm_norm_le (hp : ‖p.symm.toContinuousLinearMap‖ ≤ K)
    (hp' : ‖p'.symm.toContinuousLinearMap‖ ≤ K) (hp'' : ‖p''.symm.toContinuousLinearMap‖ ≤ K) :
    ‖(p.prodCongr (p'.prodCongr p'')).symm.toContinuousLinearMap‖ ≤ K := by
  rw [ContinuousLinearEquiv.prodCongr_symm, ContinuousLinearEquiv.prodCongr_symm]
  exact prodCongr3_norm_le (p := p.symm) (p' := p'.symm) (p'' := p''.symm) hp hp' hp''

end LedrappierYoung
