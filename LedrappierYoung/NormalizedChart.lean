import LedrappierYoung.NormalBlocks

/-!
# From unnormalized local maps to derivative blocks

Track a reference point z(x) in the regular set. The time-n chart
uses the frame at the nth predecessor of z(x). Its working domain is
the entire closed ball of radius four, leaving room for the unit tubes.
-/

open MeasureTheory Metric Set

namespace LedrappierYoung

variable {X S W V : Type} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup S] [NormedAddCommGroup W] [NormedAddCommGroup V]
    [NormedSpace ℝ S] [NormedSpace ℝ W] [NormedSpace ℝ V]
    {T : X ≃ X} {U Y : Set X} {A P : X → S ≃L[ℝ] S}
    {D Q : X → W ≃L[ℝ] W} {H R : X → V ≃L[ℝ] V} {J r : X → ℝ}
    {c b σ ξ χ l ν δ η ε α K M : ℝ}

local notation "E" => S × W × V
variable {d : X → Set X} {p : X → X → S × W × V} {f : X → S × W × V → S × W × V}
    {z : X → X} {Z : Set X} {u v w : ℝ}

noncomputable def jointFrame (P : X → S ≃L[ℝ] S) (Q : X → W ≃L[ℝ] W)
    (R : X → V ≃L[ℝ] V) (x : X) : E ≃L[ℝ] E :=
  (P x).prodCongr ((Q x).prodCongr (R x))

noncomputable def normalChart (T : X ≃ X) (z : X → X)
    (d : X → Set X) (p : X → X → E) (f : X → E → E)
    (D : X → W ≃L[ℝ] W) (H : X → V ≃L[ℝ] V)
    (P : X → S ≃L[ℝ] S) (Q : X → W ≃L[ℝ] W) (R : X → V ≃L[ℝ] V) :
    MovingChart X S W V :=
  let L := jointFrame P Q R
  let y := fun x n => T.symm^[n] (z x)
  { domain := fun x n => d (y x n) ∩
      {a | L (y x n) (p (y x n) a) ∈ closedBall 0 4}
    read := fun x n a => L (y x n) (p (y x n) a)
    K := fun _ _ => closedBall 0 4
    F := fun x n => framedMap (L (y x n)) (L (T.symm (y x n))) (f (y x n))
    B := fun x n => ((adaptedStep T D Q (y x n)).symm.prodCongr
      (adaptedStep T H R (y x n)).symm).toContinuousLinearMap }

/-- Assumptions in the original local coordinates. No small perturbation
or one-step spectral estimates are required here. -/
structure RawDerivative (U : Set X) (f : X → E → E) (A : X → S ≃L[ℝ] S)
    (D : X → W ≃L[ℝ] W) (H : X → V ≃L[ℝ] V) (M α : ℝ) : Prop where
  size : 1 ≤ M
  exponent : 0 < α
  diff : ∀ x ∈ U, ∀ a ∈ closedBall (0 : E) 1, DifferentiableAt ℝ (f x) a
  linear : ∀ x ∈ U, HasFDerivAt (f x) ((A x).toContinuousLinearMap.prodMap
    ((D x).toContinuousLinearMap.prodMap (H x).toContinuousLinearMap)) 0
  holder : ∀ x ∈ U, ∀ a ∈ closedBall (0 : E) 1,
    ‖fderiv ℝ (f x) a - fderiv ℝ (f x) 0‖ ≤ M * dist a 0 ^ α

/-- The Hölder coefficient may depend on the output center of the
backward chart map. -/
structure VariableDerivative (T : X ≃ X) (U : Set X) (f : X → E → E) (A : X → S ≃L[ℝ] S)
    (D : X → W ≃L[ℝ] W) (H : X → V ≃L[ℝ] V) (C : X → ℝ) (M α : ℝ) : Prop where
  cost : ChartCost T U C
  size : 1 ≤ M
  exponent : 0 < α
  diff : ∀ x ∈ U, ∀ a ∈ closedBall (0 : E) 1, DifferentiableAt ℝ (f x) a
  linear : ∀ x ∈ U, HasFDerivAt (f x) ((A x).toContinuousLinearMap.prodMap
    ((D x).toContinuousLinearMap.prodMap (H x).toContinuousLinearMap)) 0
  holder : ∀ x ∈ U, ∀ a ∈ closedBall (0 : E) 1,
    ‖fderiv ℝ (f x) a - fderiv ℝ (f x) 0‖ ≤ (M * C (T.symm x)) * dist a 0 ^ α

theorem RawDerivative.toVariable (G : RawDerivative U f A D H M α) :
    VariableDerivative T U f A D H (fun _ => 1) M α :=
  ⟨ChartCost.unit, G.size, G.exponent, G.diff, G.linear, by simpa only [mul_one] using G.holder⟩

theorem VariableDerivative.blocks {C : X → ℝ} (G : VariableDerivative T U f A D H C M α)
    (hY : Y ⊆ U) (L : RegularScale μ T Y J r M α ε η)
    (herr : ∀ x ∈ Y, Real.exp η * J (T.symm x) * (M * C (T.symm x)) * r x ^ α ≤ ε)
    (hP : NormalBlock T Y A P J r c u) (hQ : NormalBlock T Y D Q J r (-χ) v)
    (hR : NormalBlock T Y H R J r b w)
    (hfast : c + u ≤ -l) (hmid : v ≤ δ) (hslow : -ν ≤ b - w)
    (hz : MapsTo z Z Y) :
    (normalChart T z d p f D H P Q R).DerivativeBlocks Z l χ ν δ ε := by
  intro x hx n
  let y := T.symm^[n] (z x)
  have hy : y ∈ Y := L.mem (hz hx) n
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
  obtain ⟨hd, he⟩ := scaled_derivative (L.pos y) (L.small y) hI hO (G.diff y (hY hy))
    (G.linear y (hY hy)) (mul_nonneg (zero_le_one.trans G.size)
      (zero_le_one.trans (G.cost.one (T.symm y)))) G.exponent (G.holder y (hY hy)) (herr y hy)
  unfold jointFrame at he
  rw [framedLinear_prodMap] at he
  refine ⟨convex_closedBall _ _, hd, (adaptedStep T A P y).toContinuousLinearMap,
    adaptedStep T D Q y, adaptedStep T H R y, rfl,
    (hP.upper _ hy).trans (Real.exp_le_exp.mpr hfast),
    (hQ.upper _ hy).trans (Real.exp_le_exp.mpr (by linarith only [hmid])), ?_, ?_, he⟩
  · exact fun a => (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (by linarith only [hmid])) (norm_nonneg a)).trans (hQ.lower _ hy a)
  · exact fun a => (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hslow)
      (norm_nonneg a)).trans (hR.lower _ hy a)

theorem RawDerivative.blocks (G : RawDerivative U f A D H M α)
    (hY : Y ⊆ U) (L : RegularScale μ T Y J r M α ε η)
    (hP : NormalBlock T Y A P J r c u) (hQ : NormalBlock T Y D Q J r (-χ) v)
    (hR : NormalBlock T Y H R J r b w)
    (hfast : c + u ≤ -l) (hmid : v ≤ δ) (hslow : -ν ≤ b - w)
    (hz : MapsTo z Z Y) :
    (normalChart T z d p f D H P Q R).DerivativeBlocks Z l χ ν δ ε := by
  apply G.toVariable.blocks hY L _ hP hQ hR hfast hmid hslow hz
  simpa only [mul_one] using L.error

end LedrappierYoung
