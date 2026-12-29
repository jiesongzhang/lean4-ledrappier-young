import LedrappierYoung.ComponentVolume
import LedrappierYoung.AllMeasures

/-!
# Integrated entropy, positive Lyapunov sums and absolute continuity

A component with no positive exponent contributes zero to both
integrals. We compare the entropy and the full positive sum before
integrating, so equality cannot arise by cancellation.
-/

open MeasureTheory ProbabilityTheory ErgodicTheory ErgodicTheory.Entropy Bundle Manifold Set Filter
open InvariantGraphs SmoothDynamics.Frame
open scoped Matrix.Norms.L2Operator

namespace LedrappierYoung

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," X ")" => (fun x : X => TangentSpace I(d) x)

section
variable {d k : ℕ} {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [ChartedSpace V(d) X] [IsManifold I(d) 1 X] [RiemannianBundle TX(d,X)]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X}
    {U : Set X} {lam : Fin k → ℝ} {W : ∀ x : X, Fin k → Submodule ℝ (TangentSpace I(d) x)}

/-- The positive Lyapunov sum is an integrable invariant function. Its
value on a component is determined by pointwise tangent rate tests. -/
def IntegratedVolume (d : ℕ) {X : Type} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [CompactSpace X] [ChartedSpace V(d) X] [IsManifold I(d) 1 X]
    [RiemannianBundle TX(d,X)] (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X) : Prop :=
  IntegratedFormula d μ T ∧
  ∃ p : X → ℝ, Measurable p ∧ Integrable p μ ∧ (∀ x, p (T x) = p x) ∧
    (∀ᵐ x ∂μ,
      let ν := ergodicComponentKernel μ T x
      VolumeFormula d ν T ∧ VolumeFormula d ν T.symm ∧
      (∀ᵐ y ∂ν, HasPositiveLyapunovSum d T y (p x)) ∧
      ksEntropy ν T ≤ (p x : EReal) ∧ (ksEntropy ν T = (p x : EReal) ↔ UnstableAC d ν T)) ∧
    ksEntropy μ T ≤ ((∫ x, p x ∂μ : ℝ) : EReal) ∧
    (ksEntropy μ T = ((∫ x, p x ∂μ : ℝ) : EReal) ↔
      ∀ᵐ x ∂μ, UnstableAC d (ergodicComponentKernel μ T x) T)

variable [IsContinuousRiemannianBundle V(d) TX(d,X)] [IsRiemannianManifold I(d) X]

theorem ledrappier_young_volume_integrated (ht : MeasurePreserving T μ μ)
    (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    {α : ℝ} (hh : ChartHolder d T α) : IntegratedVolume d μ T := by
  have H := ledrappier_young_integrated (T := T) ht hf hi hh
  refine ⟨H, ?_⟩
  obtain ⟨h, hint, _, he, _, hval⟩ := H
  obtain ⟨a, _, _, _⟩ := choose_metric_patches (d := d) (X := X)
  let K := ergodicComponentKernel μ T
  let f := volumeStatistic (gen a T) T
  let p (x : X) := ∫ z, f z ∂K x
  have hmeas : Measurable f := by
    obtain ⟨_, hm, _, _⟩ := gen_spec a T.toEquiv hf hi measurable_id μ
    exact measurable_volumeStatistic T hm
  have hp : Measurable p := (hmeas.stronglyMeasurable.integral_kernel (κ := K)).measurable
  obtain ⟨C, hC⟩ := exists_uniform_spectrum_bound (T := T) hf hi
  have hgood : ∀ᵐ x ∂μ,
      VolumeFormula d (K x) T ∧ VolumeFormula d (K x) T.symm ∧
      (∀ᵐ y ∂K x, HasPositiveLyapunovSum d T y (p x)) ∧
      ksEntropy (K x) T ≤ (p x : EReal) ∧ (ksEntropy (K x) T = (p x : EReal) ↔
        UnstableAC d (K x) T) ∧ p x ≤ C := by
    filter_upwards [he] with x hx
    obtain ⟨hv, hv', _⟩ := ledrappier_young_volume (T := T) hx.1 hf hi hh
    refine ⟨hv, hv', ?_⟩
    obtain ⟨_, _, _, _, _, _, _, V⟩ := hv
    obtain ⟨z, hz⟩ := V.spectrum.full.exists
    unfold p f K
    rw [V.spectrum.integral_volumeStatistic a hx.1 hf hi hz]
    exact ⟨V.spectrum.ae_hasPositiveLyapunovSum hz, (V.flag.ruelle z hz).1,
      V.pesin_iff hz, hC _ V.spectrum z hz⟩
  have hle : h ≤ᵐ[μ] p := by
    filter_upwards [he, hgood] with x hx hg
    exact EReal.coe_le_coe_iff.mp (hx.2.2.1.ge.trans hg.2.2.2.1)
  have hpint : Integrable p μ := by
    refine Integrable.of_bound hp.aestronglyMeasurable C ?_
    filter_upwards [he, hle, hgood] with x hx hl hg
    rw [Real.norm_eq_abs, abs_of_nonneg (hx.2.1.trans hl)]
    exact hg.2.2.2.2.2
  refine ⟨p, hp, hpint, fun x => ?_, ?_, ?_, ?_⟩
  · simp only [p, K, ergodicComponentKernel_comp_apply]
  · exact hgood.mono fun _ hx => ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1⟩
  · rw [hval]
    exact EReal.coe_le_coe_iff.mpr (integral_mono_ae hint hpint hle)
  · rw [hval, EReal.coe_eq_coe_iff, integral_eq_iff_of_ae_le hint hpint hle]
    constructor
    · intro ha
      filter_upwards [he, hgood, ha] with x hx hg ha'
      exact hg.2.2.2.2.1.mp (hx.2.2.1.trans (congrArg _ ha'))
    · intro ha
      filter_upwards [he, hgood, ha] with x hx hg ha'
      exact EReal.coe_eq_coe_iff.mp (hx.2.2.1.symm.trans (hg.2.2.2.2.1.mpr ha'))

end


variable {d : ℕ} {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [ChartedSpace V(d) X] [IsManifold I(d) 2 X] [RiemannianBundle TX(d,X)]
    [IsContinuousRiemannianBundle V(d) TX(d,X)] [IsRiemannianManifold I(d) X]
    {μ : Measure X} [IsProbabilityMeasure μ]

/-- No assumption on entropy, spectrum, dimension or ergodicity. -/
theorem ledrappier_young_volume_integrated_C2 (f : Diffeomorph I(d) I(d) X X 2)
    (ht : MeasurePreserving f μ μ) :
    IntegratedVolume d μ f.toHomeomorph.toMeasurableEquiv :=
  ledrappier_young_volume_integrated (T := f.toHomeomorph.toMeasurableEquiv) ht
    (f.contMDiff.of_le one_le_two) (f.symm.contMDiff.of_le one_le_two)
    (ChartHolder.of_contMDiff f.contMDiff)

end LedrappierYoung
