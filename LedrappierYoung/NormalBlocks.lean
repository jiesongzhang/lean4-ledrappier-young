import LedrappierYoung.RegularScale
import LedrappierYoung.ScaledDerivative

/-!
# Simultaneous Lyapunov coordinates for the three blocks

First choose the frames from two-sided growth. Only then take a common
slow radius, using the largest of their three costs. The resulting
operator estimates include the effect of normalization.
-/

open MeasureTheory

namespace LedrappierYoung

section OneBlock

variable {X B : Type} [MeasurableSpace X] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {T : X ≃ X} {U Y : Set X} {A P : X → B ≃L[ℝ] B}
    {c σ δ η K : ℝ} {J r : X → ℝ}

structure NormalBlock (T : X ≃ X) (Y : Set X) (A P : X → B ≃L[ℝ] B)
    (J r : X → ℝ) (c δ : ℝ) : Prop where
  read : ∀ [MeasurableSpace B] [BorelSpace B], Measurable fun p : X × B => P p.1 p.2
  write : ∀ [MeasurableSpace B] [BorelSpace B], Measurable fun p : X × B => (P p.1).symm p.2
  bound : ∀ x ∈ Y, ‖(P x).toContinuousLinearMap‖ ≤ 4 / r x * J x
  inverse : ∀ x ∈ Y, ‖(P x).symm.toContinuousLinearMap‖ ≤ r x / 4
  upper : ∀ x ∈ Y, ‖(adaptedStep T A P x).toContinuousLinearMap‖ ≤ Real.exp (c+δ)
  lower : ∀ x ∈ Y, ∀ v, Real.exp (c-δ) * ‖v‖ ≤ ‖adaptedStep T A P x v‖

theorem BlockGrowth.jump (G : BlockGrowth T U A c σ K)
    (F : BlockFrame T U A P c δ) (hd : 0 < δ) {x} (hx : x ∈ U) :
    |Real.log (frameCost (P (T.symm x))) - Real.log (frameCost (P x))| ≤
      |c| + δ + Real.log K :=
  frame_log_jump G.size (G.bound x hx) (G.inverse x hx) hd (F.step x hx)

theorem BlockFrame.normalize [FiniteDimensional ℝ B] (F : BlockFrame T U A P c δ)
    (hY : Y ⊆ U) (hr : ∀ x, 0 < r x) (hm : Measurable r)
    (hs : ∀ x, |Real.log (r (T x)) - Real.log (r x)| ≤ η)
    (hJ : ∀ x, frameCost (P x) ≤ J x) :
    NormalBlock T Y A (zoom P hr) J r c (δ+η) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _
    exact F.indexed.zoom_apply hr hm
  · intro _ _
    exact F.indexed.zoom_inverse_apply hr hm
  · intro x _
    have := hr x
    exact (zoom_bound hr P x).trans (mul_le_mul_of_nonneg_left (hJ _) (by positivity))
  · exact fun x hx => zoom_inverse hr (F.inverse x (hY hx))
  · intro x hx
    rw [← add_assoc]
    exact (F.rescale hr hs (hY hx)).1
  · intro x hx
    rw [← sub_sub]
    exact (F.rescale hr hs (hY hx)).2

end OneBlock
end LedrappierYoung

open MeasureTheory Metric Set

namespace LedrappierYoung

variable {X S W V : Type} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup S] [NormedAddCommGroup W] [NormedAddCommGroup V]
    [InnerProductSpace ℝ S] [InnerProductSpace ℝ W] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ S] [FiniteDimensional ℝ W] [FiniteDimensional ℝ V]
    {T : X ≃ X} {U Y : Set X} {A P : X → S ≃L[ℝ] S}
    {D Q : X → W ≃L[ℝ] W} {H R : X → V ≃L[ℝ] V} {J r : X → ℝ}
    {c b σ ξ χ l ν δ η ε α K M : ℝ}

local notation "E" => S × W × V

/-- The middle rate is -χ in backward time. The outer bands may
each contain several distinct exponents. -/
theorem normal_blocks [IsFiniteMeasure μ] (ht : MeasurePreserving T μ μ)
    (hi : MeasurePreserving T.symm μ μ) (hu : MeasurableSet U) (hf : ∀ᵐ x ∂μ, x ∈ U)
    (hv : ∀ x, T x ∈ U ↔ x ∈ U) (G : BlockGrowth T U A c σ K)
    (L : BlockGrowth T U D (-χ) 0 K) (N : BlockGrowth T U H b ξ K)
    (hd : 0 < δ) (hη : 0 < η) (hM : 1 ≤ M) (ha : 0 < α) (he : 0 < ε) :
    ∃ (Y : Set X) (J r : X → ℝ) (P : X → S ≃L[ℝ] S)
        (Q : X → W ≃L[ℝ] W) (R : X → V ≃L[ℝ] V),
      Y ⊆ U ∧ RegularScale μ T Y J r M α ε η ∧
      NormalBlock T Y A P J r c (σ+δ+η) ∧
      NormalBlock T Y D Q J r (-χ) (δ+η) ∧
      NormalBlock T Y H R J r b (ξ+δ+η) := by
  have hback (x) (hx : x ∈ U) : T.symm x ∈ U := by
    rwa [← hv, T.apply_symm_apply]
  obtain ⟨p, hp⟩ := G.frames hu hback (lt_add_of_pos_right σ hd)
  obtain ⟨q, hq⟩ := L.frames hu hback hd
  obtain ⟨s, hs⟩ := N.frames hu hback (lt_add_of_pos_right ξ hd)
  let J (x) := max (frameCost (p x)) (max (frameCost (q x)) (frameCost (s x)))
  have hm : Measurable J := hp.indexed.measurable_frameCost.max
    (hq.indexed.measurable_frameCost.max hs.indexed.measurable_frameCost)
  have hj (x) : 1 ≤ J x := (one_le_frameCost _).trans (le_max_left _ _)
  have jump (x) (hx : x ∈ U) := frame_log_jump_max
    (G.jump hp (add_pos_of_nonneg_of_pos G.width hd) hx) (L.jump hq hd hx)
    (N.jump hs (add_pos_of_nonneg_of_pos N.width hd) hx)
  obtain ⟨r, Y, hY, hR⟩ := regular_scale ht hi hu hf hv hm hj jump hM ha he hη
  refine ⟨Y, J, r, _, _, _, hY, hR,
    hp.normalize hY hR.pos hR.measurable hR.slow (fun _ => le_max_left _ _),
    hq.normalize hY hR.pos hR.measurable hR.slow
      (fun _ => (le_max_left _ _).trans (le_max_right _ _)),
    hs.normalize hY hR.pos hR.measurable hR.slow
      (fun _ => (le_max_right _ _).trans (le_max_right _ _))⟩

end LedrappierYoung
