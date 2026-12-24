import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Realizing a Gram series by a change of coordinates

Square summability gives convergence of every mixed inner product.
The identity term makes the sum positive definite. Matching orthonormal
bases for the two inner products realizes the form in the original space.
-/

namespace LedrappierYoung

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

-- Keep the two norm instances on distinct types until the last step.
private theorem frame_of_form {H : Type} [AddCommGroup H] [Module ℝ H]
    (e : E ≃ₗ[ℝ] H) (G : InnerProductSpace.Core ℝ H) :
    ∃ F : E ≃L[ℝ] E, ∀ x y, inner ℝ (F x) (F y) = G.inner (e x) (e y) := by
  let _ : NormedAddCommGroup H := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  let _ : InnerProductSpace ℝ H := InnerProductSpace.ofCore G.toCore
  let _ : FiniteDimensional ℝ H := e.finiteDimensional
  let f := (stdOrthonormalBasis ℝ H).equiv (stdOrthonormalBasis ℝ E) (finCongr e.finrank_eq.symm)
  exact ⟨(e.trans f.toLinearEquiv).toContinuousLinearEquiv, fun x y => f.inner_map_map (e x) (e y)⟩

/-- A linear change of coordinates realizing the full bilinear Gram series. -/
theorem exists_gram_frame_inner (D : ℤ → E →L[ℝ] E) (h0 : D 0 = ContinuousLinearMap.id ℝ E)
    (hs : ∀ v : E, Summable fun k : ℤ => ‖D k v‖ ^ 2) :
    ∃ F : E ≃L[ℝ] E, ∀ x y, inner ℝ (F x) (F y) = ∑' k : ℤ, inner ℝ (D k x) (D k y) := by
  have mixed (x y : E) : Summable fun k => inner ℝ (D k x) (D k y) := by
    apply Summable.of_norm_bounded ((hs x).add (hs y))
    intro k
    refine (norm_inner_le_norm _ _).trans ?_
    nlinarith only [two_mul_le_add_sq ‖D k x‖ ‖D k y‖,
      mul_nonneg (norm_nonneg (D k x)) (norm_nonneg (D k y))]
  let G : InnerProductSpace.Core ℝ E := {
    inner := fun x y => ∑' k : ℤ, inner ℝ (D k x) (D k y)
    conj_inner_symm := by
      intro x y
      rw [RCLike.conj_to_real]
      exact tsum_congr fun k => real_inner_comm _ _
    re_inner_nonneg := by
      intro x
      simp only [RCLike.re_to_real, real_inner_self_eq_norm_sq]
      exact tsum_nonneg fun _ => sq_nonneg _
    add_left := by
      intro x y z
      simp only [map_add, inner_add_left]
      exact (mixed x z).tsum_add (mixed y z)
    smul_left := by
      intro x y r
      simp only [map_smul, real_inner_smul_left, RCLike.conj_to_real, tsum_mul_left]
    definite := by
      intro x hx
      simp only [real_inner_self_eq_norm_sq] at hx
      have h := (hs x).le_tsum 0 fun _ _ => sq_nonneg _
      rw [hx, h0, ContinuousLinearMap.id_apply] at h
      exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero (le_antisymm h (sq_nonneg _))) }
  exact frame_of_form (LinearEquiv.refl ℝ E) G

/-- The quadratic series is the squared norm in linear coordinates. -/
theorem exists_gram_frame (D : ℤ → E →L[ℝ] E) (h0 : D 0 = ContinuousLinearMap.id ℝ E)
    (hs : ∀ v : E, Summable fun k : ℤ => ‖D k v‖ ^ 2) :
    ∃ F : E ≃L[ℝ] E, ∀ v : E, ‖F v‖ ^ 2 = ∑' k : ℤ, ‖D k v‖ ^ 2 := by
  obtain ⟨F, hF⟩ := exists_gram_frame_inner D h0 hs
  exact ⟨F, fun v => by simpa only [real_inner_self_eq_norm_sq] using hF v v⟩

end LedrappierYoung
