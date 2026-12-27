import LedrappierYoung.AllSpectra
import LedrappierYoung.ComponentFormula
import LedrappierYoung.EntropyBound

/-!
# Ledrappier–Young sums for arbitrary invariant probabilities

Use the ergodic components of the given measure in both directions.
The integrand is integrable and equals the common value of the forward and inverse sums on
almost every component.
-/

noncomputable section

open MeasureTheory ProbabilityTheory ErgodicTheory.Entropy Bundle Manifold
open scoped Topology

namespace LedrappierYoung

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," X ")" => (fun x : X => TangentSpace I(d) x)

section
variable {d : ℕ} {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [ChartedSpace V(d) X] [IsManifold I(d) 1 X] [RiemannianBundle TX(d,X)]
    [IsContinuousRiemannianBundle V(d) TX(d,X)] [IsRiemannianManifold I(d) X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X}

/-- The component integral for a diffeomorphism with locally Hölder derivative. -/
theorem ledrappier_young_integrated (ht : MeasurePreserving T μ μ)
    (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    {α : ℝ} (hh : ChartHolder d T α) :
    IntegratedFormula d μ T := by
  apply integrated_of_ae_components ht (exists_uniform_entropy_bound (T := T) hf hi)
  exact (ae_ergodic_ergodicComponentKernel ht).mono fun _ hx =>
    ledrappier_young_all_spectra hx hf hi hh

end

variable {d : ℕ} {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [ChartedSpace V(d) X] [IsManifold I(d) 2 X] [RiemannianBundle TX(d,X)]
    [IsContinuousRiemannianBundle V(d) TX(d,X)] [IsRiemannianManifold I(d) X]
    {μ : Measure X} [IsProbabilityMeasure μ]

/-- No assumption on entropy, spectrum, dimension or ergodicity. -/
theorem ledrappier_young_integrated_C2 (f : Diffeomorph I(d) I(d) X X 2)
    (ht : MeasurePreserving f μ μ) :
    IntegratedFormula d μ f.toHomeomorph.toMeasurableEquiv :=
  ledrappier_young_integrated (T := f.toHomeomorph.toMeasurableEquiv) ht
    (f.contMDiff.of_le one_le_two) (f.symm.contMDiff.of_le one_le_two)
    (ChartHolder.of_contMDiff f.contMDiff)

end LedrappierYoung
