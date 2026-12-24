import LedrappierYoung.PositiveSpectrum
import LedrappierYoung.ZeroFlag

/-!
# The entropy and dimension formula with neutral directions

The conclusion keeps every exponent in the tangent splitting, including
zero. The flag only uses the positive exponents. Zero entropy requires no
spectral restriction. In arbitrary dimension it thus suffices to exclude
a zero exponent when entropy is positive.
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

/-- The tangent spectrum and the entire flag, allowing centre directions. -/
def EntropyDimensionFormula (d : ℕ) {X : Type} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [CompactSpace X] [ChartedSpace V(d) X] [IsManifold I(d) 1 X]
    [RiemannianBundle TX(d,X)] (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X) : Prop :=
  ∃ (k : ℕ) (lam : Fin k → ℝ) (U : Set X)
    (W : ∀ x : X, Fin k → Submodule ℝ (TangentSpace I(d) x))
    (q : ℕ) (L : ℕ → Label X) (δ : ℕ → ℝ),
    TangentSpectrum μ T U lam W ∧ UnstableFlag μ T U lam W q L δ

theorem RiemannianFormula.toEntropyDimensionFormula (H : RiemannianFormula d μ T) :
    EntropyDimensionFormula d μ T := by
  obtain ⟨k, lam, U, W, q, L, δ, S, _, F⟩ := H
  exact ⟨k, lam, U, W, q, L, δ, S, F⟩

/-- Both time directions with the same KS entropy. -/
def TwoSidedFormula (d : ℕ) {X : Type} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [CompactSpace X] [ChartedSpace V(d) X] [IsManifold I(d) 1 X]
    [RiemannianBundle TX(d,X)] (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X) : Prop :=
  EntropyDimensionFormula d μ T ∧ EntropyDimensionFormula d μ T.symm ∧
    ksEntropy μ T.symm = ksEntropy μ T

variable [IsContinuousRiemannianBundle V(d) TX(d,X)] [IsRiemannianManifold I(d) X]

/-- This covers zero entropy even with positive, zero and negative
exponents simultaneously. -/
theorem ledrappier_young_zero_entropy (ht : Ergodic T μ)
    (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    {α : ℝ} (hh : ChartHolder d T α) (hz : ksEntropy μ T = 0) :
    EntropyDimensionFormula d μ T := by
  obtain ⟨a, O, B, P⟩ := choose_metric_patches (d := d) (X := X)
  obtain ⟨k, lam, E, rank, U, R⟩ := derivative_splitting a ht hf hi
  obtain ⟨q, F⟩ := R.zero_flag P ht hf hi (hh.inverse hf hi) hz
  exact ⟨k, lam, U, _, q, _, _, R.tangent_spectrum hf hi, F⟩

/-- A sufficient hypothesis involving only the forward derivative. -/
theorem ledrappier_young_of_positive_entropy_hyperbolic (ht : Ergodic T μ)
    (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    {α : ℝ} (hh : ChartHolder d T α)
    (hn : 0 < ksEntropy μ T → NoZeroRate d μ T) :
    TwoSidedFormula d μ T := by
  rcases (ksEntropy_nonneg ht.toMeasurePreserving).eq_or_lt with hz | hp
  · have he := ksEntropy_symm (T := T) ht.toMeasurePreserving
    exact ⟨ledrappier_young_zero_entropy ht hf hi hh hz.symm,
      ledrappier_young_zero_entropy (T := T.symm) (Ergodic.symm (e := T) ht)
        hi hf (hh.inverse hf hi) (he.trans hz.symm), he⟩
  · obtain ⟨H, G, he⟩ := ledrappier_young_both ht hf hi hh (hn hp)
    exact ⟨H.toEntropyDimensionFormula, G.toEntropyDimensionFormula, he⟩

/-- No need to assume hyperbolicity or to give the entropy if the
spectrum does not contain three rates of strict signs +, zero and −. -/
theorem ledrappier_young_no_mixed_center (ht : Ergodic T μ)
    (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    {α : ℝ} (hh : ChartHolder d T α)
    (hn : ∀ᵐ x ∂μ, ∀ u s : ℝ, 0 < u → s < 0 → HasExponent d T x u →
      HasExponent d T x s → ¬ HasExponent d T x 0) :
    TwoSidedFormula d μ T := by
  apply ledrappier_young_of_positive_entropy_hyperbolic ht hf hi hh
  intro hp
  obtain ⟨u, s, hu, hs, h⟩ := positive_entropy_spectrum ht hf hi hh hp
  filter_upwards [hn, h] with x hx hxs v hv hr
  exact hx u s hu hs hxs.1 hxs.2.1 ⟨v, hv, hr⟩

end LedrappierYoung
