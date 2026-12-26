import LedrappierYoung.ObservedFormula

/-!
# Observed Ledrappier–Young formulas for all ergodic probabilities

These entry points include positive entropy with a zero exponent. They
describe the exact conditional laws for the constructed increasing labels.
-/

noncomputable section

open MeasureTheory ErgodicTheory ErgodicTheory.Entropy Bundle Manifold Set Filter
open InvariantGraphs InvariantGraphs.LedrappierYoung
open SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open scoped Matrix.Norms.L2Operator Topology

namespace LedrappierYoung

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," X ")" => (fun x : X => TangentSpace I(d) x)

section
variable {d : ℕ} {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [ChartedSpace V(d) X] [IsManifold I(d) 1 X] [RiemannianBundle TX(d,X)]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X}

variable [IsContinuousRiemannianBundle V(d) TX(d,X)] [IsRiemannianManifold I(d) X]

/-- A single direction, including the empty list of positive exponents. -/
theorem observed_formula (ht : Ergodic T μ)
    (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    {α : ℝ} (hh : ChartHolder d T α) :
    ObservedFormula d μ T := by
  obtain ⟨a, O, B, P⟩ := choose_metric_patches (d := d) (X := X)
  obtain ⟨k, lam, E, rank, U, R⟩ := derivative_splitting a ht hf hi
  obtain ⟨q, L, δ, H⟩ := R.observed_manifold P ht hf hi hh
  exact ⟨k, lam, U, _, q, L, δ, R.tangent_spectrum hf hi, H⟩

/-- The two flags give the same total entropy. -/
theorem observed_both (ht : Ergodic T μ)
    (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    {α : ℝ} (hh : ChartHolder d T α) :
    ObservedFormula d μ T ∧ ObservedFormula d μ T.symm ∧ ksEntropy μ T.symm = ksEntropy μ T :=
  ⟨observed_formula ht hf hi hh,
    observed_formula (T := T.symm) (Ergodic.symm (e := T) ht) hi hf (hh.inverse hf hi),
    ksEntropy_symm (T := T) ht.toMeasurePreserving⟩

/-- All dimensions and all spectra, for a map with locally Hölder derivative. -/
theorem ledrappier_young_observed (f : Diffeomorph I(d) I(d) X X 1)
    (ht : Ergodic f μ) {α : ℝ} (hh : ChartHolder d f α) :
    let T := f.toHomeomorph.toMeasurableEquiv
    ObservedFormula d μ T ∧ ObservedFormula d μ T.symm ∧ ksEntropy μ T.symm = ksEntropy μ T :=
  observed_both (T := f.toHomeomorph.toMeasurableEquiv) ht
    f.contMDiff f.symm.contMDiff hh


end

variable {d : ℕ} {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [ChartedSpace V(d) X] [IsManifold I(d) 2 X] [RiemannianBundle TX(d,X)]
    [IsContinuousRiemannianBundle V(d) TX(d,X)] [IsRiemannianManifold I(d) X]
    {μ : Measure X} [IsProbabilityMeasure μ]

/-- C² case. There are no additional assumptions on entropy or exponents. -/
theorem ledrappier_young_observed_C2 (f : Diffeomorph I(d) I(d) X X 2)
    (ht : Ergodic f μ) :
    let T := f.toHomeomorph.toMeasurableEquiv
    ObservedFormula d μ T ∧ ObservedFormula d μ T.symm ∧ ksEntropy μ T.symm = ksEntropy μ T :=
  observed_both (T := f.toHomeomorph.toMeasurableEquiv) ht
    (f.contMDiff.of_le one_le_two) (f.symm.contMDiff.of_le one_le_two)
    (ChartHolder.of_contMDiff f.contMDiff)

end LedrappierYoung
