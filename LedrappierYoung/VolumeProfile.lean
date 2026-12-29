import LedrappierYoung.TangentFormula
import LedrappierYoung.ComponentTransfer
import LedrappierYoung.ShiftedUpper
import LedrappierYoung.ShiftedLower
import LedrappierYoung.SpectrumUnique
import Mathlib.Probability.Kernel.MeasurableIntegral
import LedrappierYoung.BandCocycle
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# A measurable statistic for forward volume growth

In the backward cocycle convention, negative time gives the forward
product. Its volume growth is observable without specifying any
splitting, dimension of an expanding band, or invariant measure.
-/

open MeasureTheory ProbabilityTheory Bundle Manifold SmoothDynamics.Frame
open Filter ErgodicTheory SmoothDynamics.PesinBlocks
open scoped Topology Matrix.Norms.L2Operator

namespace LedrappierYoung

variable {X : Type} [MeasurableSpace X] {d : ℕ} {A : X → Matrix (Fin d) (Fin d) ℝ}

/-- Upper exponential growth rate of the forward volume envelope. -/
noncomputable def shiftedStatistic (A : X → Matrix (Fin d) (Fin d) ℝ)
    (T : X ≃ᵐ X) (s : ℝ) (x : X) : ℝ :=
  limsup (fun n : ℕ =>
    Real.log (volumeEnvelope (Real.exp (-s * (n : ℝ)) • backwardOrbitCLM A T x (-(n : ℤ)))) / (n : ℝ)) atTop

set_option maxHeartbeats 1000000 in
theorem measurable_shiftedStatistic (T : X ≃ᵐ X) (hA : Measurable A) (s : ℝ) :
    Measurable (shiftedStatistic A T s) := by
  have hc : Continuous (fun M : Fin d → Fin d → ℝ =>
      Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (Matrix.of M)) :=
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv.toLinearMap
      |>.continuous_of_finiteDimensional
  have hm : Measurable (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)) := hc.measurable
  have hf (n : ℕ) : Measurable (fun x => backwardOrbitCLM A T x (-(n : ℤ))) :=
    hm.comp (measurable_cocycleZ (T := T) hA (-(-(n : ℤ))))
  exact Measurable.limsup (f := fun (n : ℕ) x =>
    Real.log (volumeEnvelope (Real.exp (-s * (n : ℝ)) • backwardOrbitCLM A T x (-(n : ℤ)))) / (n : ℝ))
      fun n => (measurable_volumeEnvelope.comp ((hf n).const_smul (Real.exp (-s * (n : ℝ))))).log.div measurable_const

variable [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X}

/-- Average of the shifted statistic on a component. The same definition
works even when the multiplicities vary from one component to another. -/
noncomputable def volumeProfile (μ : Measure X) [IsProbabilityMeasure μ]
    (A : X → Matrix (Fin d) (Fin d) ℝ) (T : X ≃ᵐ X) (x : X) (s : ℝ) : ℝ :=
  ∫ z, shiftedStatistic A T s z ∂ergodicComponentKernel μ T x

theorem measurable_volumeProfile (hA : Measurable A) (s : ℝ) :
    Measurable (fun x => volumeProfile μ A T x s) :=
  ((measurable_shiftedStatistic T hA s).stronglyMeasurable.integral_kernel
    (κ := ergodicComponentKernel μ T)).measurable

local notation "V(" n ")" => EuclideanSpace ℝ (Fin n)
local notation "I(" n ")" => 𝓘(ℝ, V(n))

section
variable {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    [ChartedSpace V(d) M] [IsManifold I(d) 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I(d) x)]
    {ν : Measure M} [IsProbabilityMeasure ν] {f : M ≃ᵐ M}
    {a : Choice d M} {U : Set M} {k : ℕ} {lam : Fin k → ℝ}
    {E : Fin k → M → Submodule ℝ V(d)} {rank : Finset (Fin k) → ℕ}

theorem RegularSplitting.integral_shifted (R : RegularSplitting ν f (gen a f) U k lam E rank)
    (ht : Ergodic f ν) (hf : ContMDiff I(d) I(d) 1 f) (hi : ContMDiff I(d) I(d) 1 f.symm)
    {x : M} (hx : x ∈ U) (s : ℝ) :
    (∫ y, shiftedStatistic (gen a f) f s y ∂ν) =
      ∑ j : Fin k with s < lam j, (lam j - s) * Module.finrank ℝ (E j x) := by
  obtain ⟨K, hK⟩ := generator_bound a hf hi
  have hK' (y : M) (_ : y ∈ U) : ‖gen a f y‖ ≤ max 1 K ∧ ‖(gen a f y)⁻¹‖ ≤ max 1 K :=
    ⟨(hK y).1.trans (le_max_right _ _), (hK y).2.trans (le_max_right _ _)⟩
  have he : ∀ᵐ y ∂ν, shiftedStatistic (gen a f) f s y =
      ∑ j : Fin k with s < lam j, (lam j - s) * Module.finrank ℝ (E j x) := by
    filter_upwards [R.full, R.shifted_lower ht (le_max_left _ _) hK' s] with y hy hl
    have ht' : Tendsto (fun n : ℕ => Real.log (volumeEnvelope (Real.exp (-s * (n : ℝ)) •
        backwardOrbitCLM (gen a f) f y (-(n : ℤ)))) / (n : ℝ)) atTop
        (𝓝 (∑ j : Fin k with s < lam j, (lam j - s) * Module.finrank ℝ (E j y))) :=
      tendsto_order.mpr ⟨hl, R.shifted_upper hy s⟩
    refine ht'.limsup_eq.trans (Finset.sum_congr rfl fun j _ => ?_)
    have h := (R.tangent_spectrum hf hi).rank_eq hy hx j
    simp only [rank_tangentBand] at h
    rw [h]
  rw [integral_congr_ae he, integral_const, probReal_univ, one_smul]

end
end LedrappierYoung
