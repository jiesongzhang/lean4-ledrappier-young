import LedrappierYoung.LyapunovFrame
import LedrappierYoung.ChartRadius

/-!
# Normalizing slowly varying working balls

Dilate by 4/r. The ratio of successive radii contributes one more
tolerance to each end of the spectral interval.
-/

open MeasureTheory

namespace LedrappierYoung

variable {X E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {T : X ≃ X} {U : Set X} {A F : X → E ≃L[ℝ] E} {c δ η : ℝ} {r : X → ℝ}

noncomputable def zoom (F : X → E ≃L[ℝ] E) (hr : ∀ x, 0 < r x) (x : X) : E ≃L[ℝ] E :=
  (F x).trans (LinearEquiv.smulOfNeZero ℝ E (4/r x)
    (by have := hr x; positivity)).toContinuousLinearEquiv

theorem zoom_norm (hr : ∀ x, 0 < r x) (F : X → E ≃L[ℝ] E) (x : X) (v : E) :
    ‖zoom F hr x v‖ = (4/r x) * ‖F x v‖ := by
  change ‖(4/r x) • F x v‖ = _
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by norm_num) (hr x).le)]

theorem zoom_bound (hr : ∀ x, 0 < r x) (F : X → E ≃L[ℝ] E) (x : X) :
    ‖(zoom F hr x).toContinuousLinearMap‖ ≤ (4/r x) * frameCost (F x) := by
  have hp := div_nonneg (by norm_num : (0:ℝ) ≤ 4) (hr x).le
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hp (frameCost_pos _).le) fun v => ?_
  change ‖zoom F hr x v‖ ≤ _
  rw [zoom_norm, mul_assoc]
  exact mul_le_mul_of_nonneg_left (((F x).toContinuousLinearMap.le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (norm_le_frameCost _) (norm_nonneg _))) hp

theorem zoom_inverse (hr : ∀ x, 0 < r x) {x : X} (h : ‖(F x).symm.toContinuousLinearMap‖ ≤ 1) :
    ‖(zoom F hr x).symm.toContinuousLinearMap‖ ≤ r x / 4 := by
  have hp := hr x
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  let w := (zoom F hr x).symm v
  have hv : ‖v‖ = (4/r x) * ‖F x w‖ := by
    simpa only [w, ContinuousLinearEquiv.apply_symm_apply] using zoom_norm hr F x w
  have hw := ((F x).symm.toContinuousLinearMap.le_opNorm (F x w)).trans
    (mul_le_of_le_one_left (norm_nonneg _) h)
  change ‖(F x).symm (F x w)‖ ≤ _ at hw
  rw [ContinuousLinearEquiv.symm_apply_apply] at hw
  refine hw.trans_eq ?_
  rw [hv]
  field_simp

theorem radius_ratio (hr : ∀ x, 0 < r x)
    (hs : ∀ x, |Real.log (r (T x)) - Real.log (r x)| ≤ η) (x : X) :
    Real.exp (-η) ≤ r x / r (T.symm x) ∧ r x / r (T.symm x) ≤ Real.exp η := by
  have h := abs_le.mp (hs (T.symm x))
  rw [T.apply_symm_apply, ← Real.log_div (hr _).ne' (hr _).ne'] at h
  rw [← Real.exp_log (div_pos (hr x) (hr (T.symm x))), Real.exp_le_exp, Real.exp_le_exp]
  exact h

variable [MeasurableSpace X]

theorem IndexedFrame.zoom_apply [MeasurableSpace E] [BorelSpace E]
    (h : IndexedFrame F) (hr : ∀ x, 0 < r x) (hm : Measurable r) :
    Measurable fun p : X × E => zoom F hr p.1 p.2 :=
  ((measurable_const (a := (4:ℝ))).div (hm.comp measurable_fst)).smul h.apply

theorem IndexedFrame.zoom_inverse_apply [MeasurableSpace E] [BorelSpace E]
    (h : IndexedFrame F) (hr : ∀ x, 0 < r x) (hm : Measurable r) :
    Measurable fun p : X × E => (zoom F hr p.1).symm p.2 := by
  have hv : Measurable fun p : X × E => (4/r p.1)⁻¹ • p.2 :=
    (((measurable_const (a := (4:ℝ))).div (hm.comp measurable_fst)).inv).smul measurable_snd
  exact h.symm.apply.comp (measurable_fst.prodMk hv)

/-- A lower vector bound and an upper operator bound after rescaling. -/
theorem BlockFrame.rescale (H : BlockFrame T U A F c δ) (hr : ∀ x, 0 < r x)
    (hs : ∀ x, |Real.log (r (T x)) - Real.log (r x)| ≤ η) {x} (hx : x ∈ U) :
    ‖(adaptedStep T A (zoom F hr) x).toContinuousLinearMap‖ ≤ Real.exp (c+δ+η) ∧
    ∀ v, Real.exp (c-δ-η) * ‖v‖ ≤ ‖adaptedStep T A (zoom F hr) x v‖ := by
  have hp := hr x
  have hq := hr (T.symm x)
  obtain ⟨hl, hu⟩ := radius_ratio hr hs x
  have hrw (v : E) :
      ‖adaptedStep T A (zoom F hr) x v‖ =
        (r x / r (T.symm x)) * ((4/r x) * ‖F (T.symm x) (A x ((zoom F hr x).symm v))‖) := by
    change ‖zoom F hr (T.symm x) (A x ((zoom F hr x).symm v))‖ = _
    rw [zoom_norm]
    field_simp
  have he (v : E) : (4/r x) * ‖F x ((zoom F hr x).symm v)‖ = ‖v‖ := by
    rw [← zoom_norm hr, ContinuousLinearEquiv.apply_symm_apply]
  have hg : 0 ≤ 4/r x := by positivity
  constructor
  · refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun v => ?_
    change ‖adaptedStep T A (zoom F hr) x v‖ ≤ _
    rw [hrw]
    refine (mul_le_mul hu (mul_le_mul_of_nonneg_left (H.step x hx _).2 hg)
      (by positivity) (Real.exp_pos _).le).trans_eq ?_
    rw [mul_left_comm (4/r x), he, ← mul_assoc, ← Real.exp_add, add_comm η]
  · intro v
    rw [hrw]
    refine le_trans ?_ (mul_le_mul hl (mul_le_mul_of_nonneg_left (H.step x hx _).1 hg)
      (by positivity) (by positivity))
    rw [mul_left_comm (4/r x), he, ← mul_assoc, ← Real.exp_add, add_comm (-η), sub_eq_add_neg]

end LedrappierYoung
