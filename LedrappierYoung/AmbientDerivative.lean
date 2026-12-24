import LedrappierYoung.NormalizedChart

/-!
# Ambient derivatives in splitting coordinates

The input map has norm at most three. It contributes one factor of
three from differentiating the composition and a factor of `3 ^ α`
from the Hölder estimate. The remaining loss is the norm of the output
map at the predecessor.
-/

open Metric

namespace LedrappierYoung

variable {X V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The derivative in ambient coordinates with a uniform Hölder bound
relative to the derivative at the origin. -/
structure AmbientDerivative (U : Set X) (f : X → V → V) (B : X → V →L[ℝ] V)
    (M α : ℝ) : Prop where
  size : 1 ≤ M
  exponent : 0 < α
  diff : ∀ x ∈ U, ∀ a ∈ closedBall (0 : V) 3, DifferentiableAt ℝ (f x) a
  linear : ∀ x ∈ U, HasFDerivAt (f x) (B x) 0
  holder : ∀ x ∈ U, ∀ a ∈ closedBall (0 : V) 3,
    ‖fderiv ℝ (f x) a - fderiv ℝ (f x) 0‖ ≤ M * dist a 0 ^ α

variable [MeasurableSpace X] {S W Z : Type}
    [NormedAddCommGroup S] [NormedAddCommGroup W] [NormedAddCommGroup Z]
    [NormedSpace ℝ S] [NormedSpace ℝ W] [NormedSpace ℝ Z]
    {U : Set X} {f : X → V → V} {B : X → V →L[ℝ] V} {M α : ℝ}

local notation "E" => S × W × Z

/-- A block diagonal representation at the origin suffices to transfer
the derivative estimates throughout the unit ball of the splitting. -/
theorem AmbientDerivative.transfer (h : AmbientDerivative U f B M α)
    {T : X ≃ X} {L : X → E →L[ℝ] V} {G : X → V →L[ℝ] E}
    {A : X → S ≃L[ℝ] S} {D : X → W ≃L[ℝ] W} {H : X → Z ≃L[ℝ] Z}
    (hc : ChartCost T U (fun x => max 1 ‖G x‖))
    (hb : ∀ x ∈ U, ‖L x‖ ≤ 3)
    (hdiag : ∀ x ∈ U, ∀ v : E,
      G (T.symm x) (B x (L x v)) = (A x v.1, D x v.2.1, H x v.2.2)) :
    VariableDerivative T U (fun x v => G (T.symm x) (f x (L x v))) A D H
      (fun x => max 1 ‖G x‖) (3 * M * (3 : ℝ) ^ α) α := by
  have hm : 0 ≤ M := zero_le_one.trans h.size
  have hball (x) (hx : x ∈ U) (v : E) (hv : v ∈ closedBall (0 : E) 1) :
      L x v ∈ closedBall (0 : V) 3 := by
    rw [mem_closedBall, dist_zero_right] at hv ⊢
    exact ((L x).le_opNorm_of_le hv).trans (by rw [mul_one]; exact hb x hx)
  have hd (x) (hx : x ∈ U) (v : E) (hv : v ∈ closedBall (0 : E) 1) :
      HasFDerivAt (fun w => G (T.symm x) (f x (L x w)))
        ((G (T.symm x)).comp ((fderiv ℝ (f x) (L x v)).comp (L x))) v :=
    (G (T.symm x)).hasFDerivAt.comp v
      ((h.diff x hx _ (hball x hx v hv)).hasFDerivAt.comp v (L x).hasFDerivAt)
  refine ⟨hc, one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) h.size)
    (Real.one_le_rpow (by norm_num) h.exponent.le), h.exponent,
    fun x hx v hv => (hd x hx v hv).differentiableAt, ?_, ?_⟩
  · intro x hx
    apply (hd x hx 0 (mem_closedBall_self zero_le_one)).congr_fderiv
    rw [map_zero, (h.linear x hx).fderiv]
    exact ContinuousLinearMap.ext (hdiag x hx)
  · intro x hx v hv
    rw [(hd x hx v hv).fderiv, (hd x hx 0 (mem_closedBall_self zero_le_one)).fderiv,
      map_zero, ← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.sub_comp]
    have hdist : dist (L x v) 0 ≤ 3 * dist v 0 := by
      rw [dist_zero_right, dist_zero_right]
      exact (L x).le_of_opNorm_le (hb x hx) v
    have hvar := (h.holder x hx _ (hball x hx v hv)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hdist h.exponent.le) hm)
    rw [Real.mul_rpow (by norm_num) dist_nonneg] at hvar
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine (mul_le_mul (le_max_right 1 ‖G (T.symm x)‖)
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hvar (hb x hx) (norm_nonneg _) ((norm_nonneg _).trans hvar)))
      (norm_nonneg _) (zero_le_one.trans (le_max_left _ _))).trans ?_
    exact le_of_eq (by ring)

end LedrappierYoung
