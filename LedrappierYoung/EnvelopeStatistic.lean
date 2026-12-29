import LedrappierYoung.VolumeEnvelope
import LedrappierYoung.BandCocycle
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# A measurable statistic for forward volume growth

In the backward cocycle convention, negative time gives the forward
product. Its volume growth is observable without specifying any
splitting, dimension of an expanding band, or invariant measure.
-/

open Filter ErgodicTheory SmoothDynamics.PesinBlocks
open scoped Topology Matrix.Norms.L2Operator

namespace LedrappierYoung

variable {X : Type} [MeasurableSpace X] {d : ℕ} {A : X → Matrix (Fin d) (Fin d) ℝ}

/-- Upper exponential growth rate of the forward volume envelope. -/
noncomputable def volumeStatistic (A : X → Matrix (Fin d) (Fin d) ℝ)
    (T : X ≃ᵐ X) (x : X) : ℝ :=
  limsup (fun n : ℕ =>
    Real.log (volumeEnvelope (backwardOrbitCLM A T x (-(n : ℤ)))) / (n : ℝ)) atTop

theorem measurable_forwardOrbitCLM (T : X ≃ᵐ X) (hA : Measurable A) (n : ℕ) :
    Measurable (fun x => backwardOrbitCLM A T x (-(n : ℤ))) := by
  have hc : Continuous (fun M : Fin d → Fin d → ℝ =>
      Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (Matrix.of M)) :=
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv.toLinearMap
      |>.continuous_of_finiteDimensional
  have hm : Measurable (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)) := hc.measurable
  exact hm.comp (measurable_cocycleZ (T := T) hA (-(-(n : ℤ))))

theorem measurable_volumeStatistic (T : X ≃ᵐ X) (hA : Measurable A) :
    Measurable (volumeStatistic A T) := by
  exact Measurable.limsup (f := fun (n : ℕ) x =>
    Real.log (volumeEnvelope (backwardOrbitCLM A T x (-(n : ℤ)))) / (n : ℝ))
      fun n => (measurable_volumeEnvelope.comp (measurable_forwardOrbitCLM T hA n)).log.div measurable_const

/-- At points where the rate exists, the statistic equals the ordinary limit. -/
theorem volumeStatistic_eq_of_tendsto {T : X ≃ᵐ X} {x : X} {a : ℝ}
    (h : Tendsto (fun n : ℕ =>
      Real.log (volumeEnvelope (backwardOrbitCLM A T x (-(n : ℤ)))) / (n : ℝ))
      atTop (𝓝 a)) :
    volumeStatistic A T x = a :=
  h.limsup_eq

end LedrappierYoung
