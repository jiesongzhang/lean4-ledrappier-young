import LedrappierYoung.NeutralFormula
import LedrappierYoung.SaddleFormula

/-!
# Ledrappier–Young in dimension at most two

There are no spectral assumptions. Positive entropy forces both
signs and uses up the tangent dimension. The zero entropy argument
also includes measures with a centre direction.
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

variable {d : ℕ} {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [ChartedSpace V(d) X] [IsManifold I(d) 1 X] [RiemannianBundle TX(d,X)]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X}

variable [IsContinuousRiemannianBundle V(d) TX(d,X)] [IsRiemannianManifold I(d) X]

/-- The forward spectrum is a saddle pair as soon as entropy is positive. -/
theorem surface_spectrum (ht : Ergodic T μ)
    (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    {α : ℝ} (hh : ChartHolder d T α)
    (hd : d ≤ 2) (hp : 0 < ksEntropy μ T) :
    ∃ u s : ℝ, 0 < u ∧ s < 0 ∧
      ∀ᵐ x ∂μ, ∀ r, HasExponent d T x r ↔ r = u ∨ r = s := by
  obtain ⟨u, s, hu, hs, h⟩ := positive_entropy_spectrum ht hf hi hh hp
  refine ⟨u, s, hu, hs, ?_⟩
  filter_upwards [h] with x hx r
  refine ⟨hx.2.2 hd r, ?_⟩
  rintro (rfl | rfl)
  · exact hx.1
  · exact hx.2.1

/-- A positive entropy measure in dimension at most two has no zero rate. -/
theorem surface_hyperbolic (ht : Ergodic T μ)
    (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    {α : ℝ} (hh : ChartHolder d T α)
    (hd : d ≤ 2) (hp : 0 < ksEntropy μ T) : NoZeroRate d μ T := by
  obtain ⟨u, s, hu, hs, h⟩ := surface_spectrum ht hf hi hh hd hp
  filter_upwards [h] with x hx v hv hr
  exact ((hx 0).mp ⟨v, hv, hr⟩).elim hu.ne hs.ne'

/-- Two-sided formula in dimension at most two, including zero exponents. -/
theorem ledrappier_young_low_dimension (ht : Ergodic T μ)
    (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    {α : ℝ} (hh : ChartHolder d T α)
    (hd : d ≤ 2) : TwoSidedFormula d μ T :=
  ledrappier_young_of_positive_entropy_hyperbolic ht hf hi hh
    (surface_hyperbolic ht hf hi hh hd)

/-- In the positive entropy case we can also read off both conditional
dimensions using only the two exponents and the common entropy. -/
theorem surface_conditional_dimensions (ht : Ergodic T μ)
    (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    {α : ℝ} (hh : ChartHolder d T α)
    (hd : d ≤ 2) (hp : 0 < ksEntropy μ T) :
    ∃ u s du ds : ℝ, 0 < u ∧ s < 0 ∧
      (∀ᵐ x ∂μ, ∀ r, HasExponent d T x r ↔ r = u ∨ r = s) ∧
      0 < du ∧ 0 < ds ∧
      ksEntropy μ T = ((u * du : ℝ) : EReal) ∧
      ksEntropy μ T = (((-s) * ds : ℝ) : EReal) ∧
      (∃ L : Label X, FastPartition μ T.toEquiv u L) ∧
      (∃ L : Label X, FastPartition μ T.symm.toEquiv (-s) L) ∧
      (∀ L : Label X, FastPartition μ T.toEquiv u L → ∀ᵐ x ∂μ, Exact (L.law μ x) du) ∧
      (∀ L : Label X, FastPartition μ T.symm.toEquiv (-s) L → ∀ᵐ x ∂μ, Exact (L.law μ x) ds) := by
  obtain ⟨u, s, hu, hs, h⟩ := surface_spectrum ht hf hi hh hd hp
  obtain ⟨du, ds, hdu, hds, he, he', hrest⟩ := ledrappier_young_saddle ht hf hi hh hu hs h
  refine ⟨u, s, du, ds, hu, hs, h, hdu.lt_of_ne ?_, hds.lt_of_ne ?_, he, he', hrest⟩
  · rintro rfl
    exact hp.ne' (by simpa using he)
  · rintro rfl
    exact hp.ne' (by simpa using he')

section Surface

variable {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    [ChartedSpace V(2) M] [IsManifold I(2) 1 M] [RiemannianBundle TX(2,M)]
    [IsContinuousRiemannianBundle V(2) TX(2,M)] [IsRiemannianManifold I(2) M]
    {ν : Measure M} [IsProbabilityMeasure ν]

/-- Two-sided formula for every ergodic probability on a compact
Riemannian surface under a C¹ diffeomorphism with Hölder derivative. -/
theorem ledrappier_young_surface
    (f : Diffeomorph I(2) I(2) M M 1) (ht : Ergodic f ν)
    {α : ℝ} (hh : ChartHolder 2 f α) :
    TwoSidedFormula 2 ν f.toHomeomorph.toMeasurableEquiv :=
  ledrappier_young_low_dimension (T := f.toHomeomorph.toMeasurableEquiv)
    ht f.contMDiff f.symm.contMDiff hh le_rfl

end Surface

section SurfaceC2

variable {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    [ChartedSpace V(2) M] [IsManifold I(2) 2 M] [RiemannianBundle TX(2,M)]
    [IsContinuousRiemannianBundle V(2) TX(2,M)] [IsRiemannianManifold I(2) M]
    {ν : Measure M} [IsProbabilityMeasure ν]

/-- C² surface entry point. Only ergodicity is required of the probability. -/
theorem ledrappier_young_surface_C2
    (f : Diffeomorph I(2) I(2) M M 2) (ht : Ergodic f ν) :
    TwoSidedFormula 2 ν f.toHomeomorph.toMeasurableEquiv :=
  ledrappier_young_low_dimension (T := f.toHomeomorph.toMeasurableEquiv) ht
    (f.contMDiff.of_le one_le_two) (f.symm.contMDiff.of_le one_le_two)
    (ChartHolder.of_contMDiff f.contMDiff) le_rfl

end SurfaceC2
end LedrappierYoung
