import LedrappierYoung.HyperbolicMeasure
import LedrappierYoung.InverseEntropy
import LedrappierYoung.InverseHolder
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Both time directions and diffeomorphism entry points

The hypothesis excluding zero rates uses just the forward derivative.
Every exponent of the inverse is realized by a vector with the opposite
forward rate. This suffices for the inverse exclusion, without asserting
that the two rates are opposite for every vector.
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

theorem NoZeroRate.symm (hn : NoZeroRate d μ T) (ht : Ergodic T μ)
    (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm) :
    NoZeroRate d μ T.symm := by
  obtain ⟨a, _, _, _⟩ := choose_metric_patches (d := d) (X := X)
  obtain ⟨k, lam, E, rank, U, R⟩ :=
    derivative_splitting a (T := T.symm) (Ergodic.symm (e := T) ht) hi hf
  filter_upwards [R.full, hn] with x hx hzero v hv hr
  have s := R.tangent_rates hi hf x hx
  obtain ⟨i, h⟩ := s.forward v hv
  have he : lam i = 0 := tendsto_nhds_unique h.2 hr.2
  obtain ⟨w, hw, _, hneg⟩ := s.realized i
  rw [he, neg_zero] at hneg
  exact hzero w hw hneg

/-- Only the forward derivative needs a local Hölder estimate. -/
theorem ledrappier_young_holder (ht : Ergodic T μ)
    (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    {α : ℝ} (hh : ChartHolder d T α) (hn : NoZeroRate d μ T) :
    RiemannianFormula d μ T :=
  ledrappier_young_of_chart_estimates ht hf hi hh (hh.inverse hf hi) hn

/-- The two flags recover the same entropy, from stable and unstable
conditional laws respectively. -/
theorem ledrappier_young_both (ht : Ergodic T μ)
    (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    {α : ℝ} (hh : ChartHolder d T α) (hn : NoZeroRate d μ T) :
    RiemannianFormula d μ T ∧ RiemannianFormula d μ T.symm ∧
      ksEntropy μ T.symm = ksEntropy μ T := by
  have hg := hh.inverse hf hi
  exact ⟨ledrappier_young_of_chart_estimates ht hf hi hh hg hn,
    ledrappier_young_of_chart_estimates (T := T.symm) (Ergodic.symm (e := T) ht)
      hi hf hg hh (hn.symm ht hf hi), ksEntropy_symm (T := T) ht.toMeasurePreserving⟩

/-- A bundled C¹ diffeomorphism with locally Hölder derivative. -/
theorem ledrappier_young (f : Diffeomorph I(d) I(d) X X 1)
    (ht : Ergodic f μ) {α : ℝ} (hh : ChartHolder d f α) (hn : NoZeroRate d μ f) :
    RiemannianFormula d μ f.toHomeomorph.toMeasurableEquiv :=
  ledrappier_young_holder (T := f.toHomeomorph.toMeasurableEquiv) ht
    f.contMDiff f.symm.contMDiff hh hn

end

variable {d : ℕ} {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [ChartedSpace V(d) X] [IsManifold I(d) 2 X] [RiemannianBundle TX(d,X)]
    [IsContinuousRiemannianBundle V(d) TX(d,X)] [IsRiemannianManifold I(d) X]
    {μ : Measure X} [IsProbabilityMeasure μ]

/-- For a C² diffeomorphism the derivative estimate is automatic. -/
theorem ledrappier_young_C2 (f : Diffeomorph I(d) I(d) X X 2)
    (ht : Ergodic f μ) (hn : NoZeroRate d μ f) :
    RiemannianFormula d μ f.toHomeomorph.toMeasurableEquiv :=
  ledrappier_young_holder (T := f.toHomeomorph.toMeasurableEquiv) ht
    (f.contMDiff.of_le one_le_two) (f.symm.contMDiff.of_le one_le_two)
    (ChartHolder.of_contMDiff f.contMDiff) hn

end LedrappierYoung
