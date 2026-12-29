import LedrappierYoung.NormalizedChart

/-!
# Chord distortion in shrinking normalized charts

The change of frames preserves the Hölder gain from a smaller radius.
On a chord whose length is attained in the first block, applying the
inverse of the adapted first block then incurs only its inverse norm.
-/

open MeasureTheory Metric Set

namespace LedrappierYoung

section Derivative

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P Q : E ≃L[ℝ] E} {L : E →L[ℝ] E} {F : E → E} {r K M α ε ρ : ℝ}

/-- Keep the factor `ρ ^ α` when estimating the derivative on a smaller ball. -/
theorem scaled_derivative_small (hr : 0 < r) (hr' : r ≤ 1)
    (hP : ‖P.symm.toContinuousLinearMap‖ ≤ r / 4)
    (hQ : ‖Q.toContinuousLinearMap‖ * (r / 4) ≤ K)
    (hF : ∀ x ∈ closedBall (0 : E) 1, DifferentiableAt ℝ F x) (h0 : HasFDerivAt F L 0)
    (hM : 0 ≤ M) (hα : 0 < α)
    (hh : ∀ x ∈ closedBall (0 : E) 1, ‖fderiv ℝ F x - fderiv ℝ F 0‖ ≤ M * dist x 0 ^ α)
    (he : K * M * r ^ α ≤ ε) (hρ : 0 < ρ) (hρ' : ρ ≤ 1) :
    (∀ u ∈ closedBall (0 : E) ρ, DifferentiableAt ℝ (framedMap P Q F) u) ∧
      ∀ u ∈ closedBall (0 : E) ρ,
        ‖fderiv ℝ (framedMap P Q F) u - framedLinear P Q L‖ ≤ ε * ρ ^ α := by
  have hs (u : E) (hu : u ∈ closedBall (0 : E) ρ) : dist (P.symm u) 0 ≤ r * ρ := by
    rw [mem_closedBall, dist_zero_right] at hu
    rw [dist_zero_right]
    have hle : ‖P.symm.toContinuousLinearMap‖ ≤ r := hP.trans (by linarith)
    exact (P.symm.toContinuousLinearMap.le_opNorm u).trans
      (mul_le_mul hle hu (norm_nonneg u) hr.le)
  have hm (u : E) (hu : u ∈ closedBall (0 : E) ρ) : P.symm u ∈ closedBall (0 : E) 1 :=
    mem_closedBall.mpr ((hs u hu).trans ((mul_le_of_le_one_right hr.le hρ').trans hr'))
  have hd (u : E) (hu : u ∈ closedBall (0 : E) ρ) :=
    framed_hasFDerivAt P Q (hF _ (hm u hu)).hasFDerivAt
  refine ⟨fun u hu => (hd u hu).differentiableAt, fun u hu => ?_⟩
  rw [(hd u hu).fderiv, ← h0.fderiv]
  have hprod := (mul_le_mul_of_nonneg_left hP (norm_nonneg _)).trans hQ
  refine (framedLinear_sub_norm_le_of_prod hprod _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left ((hh _ (hm u hu)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg (hs u hu) hα.le) hM))
      ((mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans hprod)).trans ?_
  rw [Real.mul_rpow hr.le hρ.le, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right he (Real.rpow_nonneg hρ.le _)

end Derivative

variable {X S W V : Type} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup S] [NormedAddCommGroup W] [NormedAddCommGroup V]
    [NormedSpace ℝ S] [NormedSpace ℝ W] [NormedSpace ℝ V]
    {T : X ≃ X} {U Y : Set X} {A P : X → S ≃L[ℝ] S}
    {D Q : X → W ≃L[ℝ] W} {H R : X → V ≃L[ℝ] V} {J r C : X → ℝ}
    {c b χ η ε α M u v w₀ ρ : ℝ}
    {f : X → S × W × V → S × W × V}

local notation "E" => S × W × V

/-- Pulling the first component of a horizontal chord back by the linear
step recovers the original chord up to a relative Hölder error. -/
theorem VariableDerivative.scaled_chord (G : VariableDerivative T U f A D H C M α)
    (hY : Y ⊆ U) (L : RegularScale μ T Y J r M α ε η)
    (herr : ∀ x ∈ Y, Real.exp η * J (T.symm x) * (M * C (T.symm x)) * r x ^ α ≤ ε)
    (hP : NormalBlock T Y A P J r c u) (hQ : NormalBlock T Y D Q J r (-χ) v)
    (hR : NormalBlock T Y H R J r b w₀)
    {y : X} (hy : y ∈ Y) (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    {z w : E} (hz : z ∈ closedBall 0 ρ) (hw : w ∈ closedBall 0 ρ)
    (hzw : dist z w = dist z.1 w.1) :
    let F := framedMap (jointFrame P Q R y) (jointFrame P Q R (T.symm y)) (f y)
    let A' := adaptedStep T A P y
    ‖A'.symm ((F z).1 - (F w).1) - (z.1 - w.1)‖ ≤
      (Real.exp (-(c-u)) * ε * ρ ^ α) * dist z.1 w.1 := by
  intro F A'
  have hy' : T.symm y ∈ Y := by rwa [← L.invariant, T.apply_symm_apply]
  have hI : ‖(jointFrame P Q R y).symm.toContinuousLinearMap‖ ≤ r y / 4 :=
    prodCongr3_symm_norm_le (hP.inverse y hy) (hQ.inverse y hy) (hR.inverse y hy)
  have hO : ‖(jointFrame P Q R (T.symm y)).toContinuousLinearMap‖ * (r y / 4) ≤
      Real.exp η * J (T.symm y) := by
    have hJ := hP.bound _ hy'
    have h₁ := L.pos y
    have h₂ := L.pos (T.symm y)
    have h₃ : 0 ≤ J (T.symm y) := nonneg_of_mul_nonneg_right
      ((norm_nonneg _).trans hJ) (by positivity : 0 < 4 / r (T.symm y))
    refine (mul_le_mul_of_nonneg_right
      (prodCongr3_norm_le hJ (hQ.bound _ hy') (hR.bound _ hy'))
      (by positivity : 0 ≤ r y / 4)).trans ?_
    rw [show 4 / r (T.symm y) * J (T.symm y) * (r y / 4) =
      r y / r (T.symm y) * J (T.symm y) by field_simp]
    exact mul_le_mul_of_nonneg_right (radius_ratio L.pos L.slow y).2 h₃
  obtain ⟨hd, he⟩ := scaled_derivative_small (L.pos y) (L.small y) hI hO (G.diff y (hY hy))
    (G.linear y (hY hy)) (mul_nonneg (zero_le_one.trans G.size)
      (zero_le_one.trans (G.cost.one (T.symm y)))) G.exponent (G.holder y (hY hy)) (herr y hy)
    hρ hρ'
  have hball : Convex ℝ (closedBall (0 : E) ρ) := convex_closedBall _ _
  have hchord := hball.norm_image_sub_le_of_norm_fderiv_le' hd he hw hz
  unfold jointFrame at hchord
  rw [framedLinear_prodMap, ← dist_eq_norm z w, hzw] at hchord
  have hfirst : ‖(F z).1 - (F w).1 - A' (z.1 - w.1)‖ ≤ ε * ρ ^ α * dist z.1 w.1 :=
    (norm_fst_le _).trans hchord
  rw [Real.exp_neg, mul_assoc (Real.exp (c-u))⁻¹ ε, mul_assoc (Real.exp (c-u))⁻¹]
  apply (le_inv_mul_iff₀ (Real.exp_pos _)).mpr
  refine (hP.lower _ hy (A'.symm ((F z).1 - (F w).1) - (z.1 - w.1))).trans ?_
  change ‖A' (A'.symm ((F z).1 - (F w).1) - (z.1 - w.1))‖ ≤ _
  rw [map_sub, ContinuousLinearEquiv.apply_symm_apply]
  exact hfirst

end LedrappierYoung
