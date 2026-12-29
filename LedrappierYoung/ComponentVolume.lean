import LedrappierYoung.VolumeFormula
import LedrappierYoung.PointwiseSpectrum
import LedrappierYoung.PositiveSum
import LedrappierYoung.ComponentTransfer
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Volume growth on an ergodic component

One observable works for all invariant probabilities. We can read it
on any realization of the tangent spectrum, regardless of the frame
in which that spectrum was constructed.
-/

open MeasureTheory ProbabilityTheory ErgodicTheory ErgodicTheory.Entropy Bundle Manifold Set Filter
open InvariantGraphs SmoothDynamics.Frame
open scoped Matrix.Norms.L2Operator

namespace LedrappierYoung

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," X ")" => (fun x : X => TangentSpace I(d) x)

variable {d k : ℕ} {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [ChartedSpace V(d) X] [IsManifold I(d) 1 X] [RiemannianBundle TX(d,X)]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X}
    {U : Set X} {lam : Fin k → ℝ} {W : ∀ x : X, Fin k → Submodule ℝ (TangentSpace I(d) x)}

theorem TangentSpectrum.volumeStatistic_eq (S : TangentSpectrum μ T U lam W)
    (a : Choice d X) (ht : Ergodic T μ) (hf : ContMDiff I(d) I(d) 1 T)
    (hi : ContMDiff I(d) I(d) 1 T.symm) {x : X} (hx : x ∈ U) :
    ∀ᵐ y ∂μ, volumeStatistic (gen a T) T y =
      ∑ j : Fin k with 0 < lam j, lam j * Module.finrank ℝ (W x j) := by
  obtain ⟨_, _, _, _, U', R⟩ := derivative_splitting a ht hf hi
  obtain ⟨z, hz⟩ := R.full.exists
  obtain ⟨K, hK⟩ := generator_bound a hf hi
  have hK' (y : X) (_ : y ∈ U') : ‖gen a T y‖ ≤ max 1 K ∧ ‖(gen a T y)⁻¹‖ ≤ max 1 K :=
    ⟨(hK y).1.trans (le_max_right _ _), (hK y).2.trans (le_max_right _ _)⟩
  rw [S.positive_sum_eq (R.tangent_spectrum hf hi) hx hz]
  simpa only [rank_tangentBand] using R.volume_statistic ht (le_max_left _ _) hK' z hz

theorem TangentSpectrum.integral_volumeStatistic (S : TangentSpectrum μ T U lam W)
    (a : Choice d X) (ht : Ergodic T μ) (hf : ContMDiff I(d) I(d) 1 T)
    (hi : ContMDiff I(d) I(d) 1 T.symm) {x : X} (hx : x ∈ U) :
    (∫ y, volumeStatistic (gen a T) T y ∂μ) =
      ∑ j : Fin k with 0 < lam j, lam j * Module.finrank ℝ (W x j) := by
  rw [integral_congr_ae (S.volumeStatistic_eq a ht hf hi hx), integral_const,
    probReal_univ, one_smul]

end LedrappierYoung
