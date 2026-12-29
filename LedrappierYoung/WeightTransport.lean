import LedrappierYoung.DistortionWeight
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Transport of the weighted leaf measure

After multiplying leaf volume by the backward distortion weight, the
Jacobian in the change-of-variables formula depends only on the centre.
All assertions concern the unnormalized measures.
-/

open MeasureTheory

namespace LedrappierYoung

set_option maxHeartbeats 600000

variable {X : Type} [MeasurableSpace X]

/-- The distortion density is positive everywhere, so the weighted and
original measures are mutually absolutely continuous. -/
theorem weight_equivalent (T : X ≃ᵐ X) {J : X → ℝ} (hJ : Measurable J)
    (x : X) (α : Measure X) :
    (α.withDensity (weight T J x) ≪ α) ∧ (α ≪ α.withDensity (weight T J x)) := by
  have hw : Measurable (weight T J x) := by
    have h := (measurable_weight T hJ).comp
      ((show Measurable (fun _ : X => x) from measurable_const).prodMk measurable_id)
    simpa only [Function.comp_def, id_eq] using h
  exact ⟨withDensity_absolutelyContinuous _ _, withDensity_absolutelyContinuous'
    hw.aemeasurable (ae_of_all _ fun y => (weight_pos T J x y).ne')⟩

/-- Weighting preserves all null sets, including nonmeasurable ones. -/
theorem weight_apply_eq_zero_iff (T : X ≃ᵐ X) {J : X → ℝ} (hJ : Measurable J)
    (x : X) (α : Measure X) (s : Set X) :
    α.withDensity (weight T J x) s = 0 ↔ α s = 0 := by
  obtain ⟨h, h'⟩ := weight_equivalent T hJ x α
  exact ⟨fun hs => h' hs, fun hs => h hs⟩

/-- A change of variables on the piece `E` transports the weighted
volume by a single factor at the centre. Summability of the backward
series is required only almost everywhere for the original volume. -/
theorem weight_transport {T : X ≃ᵐ X} {x : X} {J : X → ℝ} {α β : Measure X} {E : Set X}
    (hJ : Measurable J) (hE : MeasurableSet E)
    (hvol : ∀ s : Set X, MeasurableSet s →
      β s = ∫⁻ y in T ⁻¹' s ∩ E, ENNReal.ofReal (Real.exp (J y)) ∂α)
    (hs : ∀ᵐ y ∂α, Summable (logWeightSeries T J x y)) :
    ∀ s : Set X, MeasurableSet s →
      β.withDensity (weight T J (T x)) s =
        ENNReal.ofReal (Real.exp (J x)) * α.withDensity (weight T J x) (T ⁻¹' s ∩ E) := by
  let ρ (y : X) := ENNReal.ofReal (Real.exp (J y))
  have hρ : Measurable ρ := hJ.exp.ennreal_ofReal
  have hw (z : X) : Measurable (weight T J z) := by
    have h := (measurable_weight T hJ).comp
      ((show Measurable (fun _ : X => z) from measurable_const).prodMk measurable_id)
    simpa only [Function.comp_def, id_eq] using h
  have hc : Measurable (fun y => weight T J (T x) (T y)) := (hw (T x)).comp T.measurable
  have hβ : β = ((α.restrict E).withDensity ρ).map T := by
    ext s h
    rw [Measure.map_apply T.measurable h, withDensity_apply ρ (T.measurable h),
      Measure.restrict_restrict (T.measurable h)]
    exact hvol s h
  intro s h
  rw [withDensity_apply _ h, hβ, setLIntegral_map h (hw (T x)) T.measurable,
    setLIntegral_withDensity_eq_setLIntegral_mul _ hρ hc (T.measurable h),
    Measure.restrict_restrict (T.measurable h),
    withDensity_apply _ ((T.measurable h).inter hE), ← lintegral_const_mul _ (hw x)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae hs] with y hy
  exact (mul_comm (ρ y) (weight T J (T x) (T y))).trans (weight_step hy)

end LedrappierYoung
