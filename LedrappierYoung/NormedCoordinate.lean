import LedrappierYoung.Bands

/-!
# Finite-dimensional transverse coordinates

An arbitrary norm on the transverse space gives the same backward rates.
Normalizing the coordinate change preserves the unit bound and only its
inverse Lipschitz constant enters the new prefactor.
-/

namespace LedrappierYoung

private theorem change_distance {X : Type} [MetricSpace X] {T : X ≃ X} {x y : X}
    {D D' a b f C K : ℝ} (h : BackwardControl T x y D a b f C)
    (hc : 1 ≤ C) (hk : 1 ≤ K) (hd : 0 ≤ D) (h₁ : D' ≤ D) (h₂ : D ≤ K * D') :
    BackwardControl T x y D' a b f (K * C) := by
  have hc₀ := zero_le_one.trans hc
  have H := h.weaken hc hd (le_mul_of_one_le_left hc₀ hk) le_rfl le_rfl
  refine ⟨H.ambient, ?_, fun n => h₁.trans (H.lower n)⟩
  intro n
  refine (h.upper n).trans ?_
  rw [mul_comm K C, mul_assoc C]
  apply mul_le_mul_of_nonneg_left _ hc₀
  rw [mul_add K, mul_left_comm K]
  exact add_le_add (mul_le_mul_of_nonneg_left h₂ (scale_pos _ _).le)
    (le_mul_of_one_le_left (scale_pos _ _).le hk)

/-- Transfer a bounded transverse coordinate in a finite-dimensional normed
space to sup-norm coordinates of the same dimension, preserving all rates. -/
theorem finite_coordinate {X W : Type} [MetricSpace X] [MeasurableSpace X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W] {T : X ≃ X} {A : Set X}
    {coarse : X → X → Prop} {m : ℕ} {a b f : ℝ} (hrank : Module.finrank ℝ W = m)
    (h : ∃ (π : X → W) (B : X → ℝ), Measurable π ∧ (∀ x, ‖π x‖ ≤ 1) ∧
      Measurable B ∧ (∀ x, 1 ≤ B x) ∧
      ∀ x ∈ A, ∀ y ∈ A, coarse x y → BackwardControl T x y (dist (π x) (π y)) a b f (B x)) :
    ∃ (π : X → Fin m → ℝ) (B : X → ℝ), Measurable π ∧ (∀ x, ‖π x‖ ≤ 1) ∧
      Measurable B ∧ (∀ x, 1 ≤ B x) ∧
      ∀ x ∈ A, ∀ y ∈ A, coarse x y → BackwardControl T x y (dist (π x) (π y)) a b f (B x) := by
  obtain ⟨π, B, hm, hπ, hB, hb, hp⟩ := h
  let e : W ≃L[ℝ] (Fin m → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [hrank, Module.finrank_pi, Fintype.card_fin])
  let L := max 1 ‖e.toContinuousLinearMap‖
  let J := max 1 ‖e.symm.toContinuousLinearMap‖
  have hl : 1 ≤ L := le_max_left _ _
  have hl₀ := zero_lt_one.trans_le hl
  have hj : 1 ≤ J := le_max_left _ _
  have hk : 1 ≤ J * L := hl.trans (le_mul_of_one_le_left hl₀.le hj)
  refine ⟨fun x => L⁻¹ • e (π x), fun x => J * L * B x,
    (show Measurable (fun _ : X => L⁻¹) from measurable_const).smul
      (e.continuous.measurable.comp hm), ?_,
    measurable_const.mul hB, fun x => (hb x).trans
      (le_mul_of_one_le_left (zero_le_one.trans (hb x)) hk), ?_⟩
  · intro x
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hl₀).le, inv_mul_le_iff₀ hl₀, mul_one]
    exact (e.toContinuousLinearMap.le_opNorm (π x)).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (hπ x)).trans (le_max_right _ _))
  intro x hx y hy hxy
  rw [dist_smul₀, Real.norm_of_nonneg (inv_pos.mpr hl₀).le]
  refine change_distance (hp x hx y hy hxy) (hb x) hk dist_nonneg ?_ ?_
  · rw [inv_mul_le_iff₀ hl₀]
    exact (e.toContinuousLinearMap.dist_le_opNorm (π x) (π y)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
  · rw [mul_assoc J, ← mul_assoc L, mul_inv_cancel₀ hl₀.ne', one_mul]
    have h' := e.symm.toContinuousLinearMap.dist_le_opNorm (e (π x)) (e (π y))
    change dist (e.symm (e (π x))) (e.symm (e (π y))) ≤ _ at h'
    rw [e.symm_apply_apply, e.symm_apply_apply] at h'
    exact h'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)

end LedrappierYoung
