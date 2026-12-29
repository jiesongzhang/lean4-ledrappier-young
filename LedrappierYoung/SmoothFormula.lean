import LedrappierYoung.SmoothAtom
import LedrappierYoung.AllMeasures

/-!
# The entropy and dimension formula with C¹ plaques

In each direction the same flag gives the entropy increments, the exact
conditional dimensions and the local traces of differentiable plaques.
No restriction on the tangent spectrum is imposed.
-/

noncomputable section

open MeasureTheory ProbabilityTheory ErgodicTheory ErgodicTheory.Entropy Bundle Manifold
open InvariantGraphs SmoothDynamics.Frame

namespace LedrappierYoung

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," X ")" => (fun x : X => TangentSpace I(d) x)

/-- All positive levels on a single invariant conull set. -/
def SmoothFormula (d : ℕ) {X : Type} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [CompactSpace X] [ChartedSpace V(d) X] [IsManifold I(d) 1 X]
    [RiemannianBundle TX(d,X)] (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X) : Prop :=
  ∃ (k : ℕ) (lam : Fin k → ℝ) (U : Set X)
    (W : ∀ x : X, Fin k → Submodule ℝ (TangentSpace I(d) x))
    (q : ℕ) (L : ℕ → Label X) (δ : ℕ → ℝ),
    TangentSpectrum μ T U lam W ∧ UnstableFlag μ T U lam W q L δ ∧
    ∃ Y : Set X, MeasurableSet Y ∧ (∀ᵐ x ∂μ, x ∈ Y) ∧ Y ⊆ U ∧ (∀ x, T x ∈ Y ↔ x ∈ Y) ∧
      ∀ x ∈ Y, ∀ i, 0 < lam i → SmoothAtom T.toEquiv Y (L (i.val+1)) (lam i)
        (fun y => ⨆ l ∈ Finset.Iic i, W y l) x

section
variable {d : ℕ} {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [ChartedSpace V(d) X] [IsManifold I(d) 1 X] [RiemannianBundle TX(d,X)]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X}

theorem SmoothFormula.forget (h : SmoothFormula d μ T) : EntropyDimensionFormula d μ T := by
  obtain ⟨k, lam, U, W, q, L, δ, S, H, _⟩ := h
  exact ⟨k, lam, U, W, q, L, δ, S, H⟩

variable [IsContinuousRiemannianBundle V(d) TX(d,X)] [IsRiemannianManifold I(d) X]

theorem smooth_formula (ht : Ergodic T μ) (hf : ContMDiff I(d) I(d) 1 T)
    (hi : ContMDiff I(d) I(d) 1 T.symm) {α : ℝ} (hh : ChartHolder d T α) :
    SmoothFormula d μ T := by
  obtain ⟨a, O, B, P⟩ := choose_metric_patches (d := d) (X := X)
  obtain ⟨k, lam, E, rank, U, R⟩ := derivative_splitting a ht hf hi
  obtain ⟨q, L, δ, H⟩ := R.unstable_flag P ht hf hi hh
  exact ⟨k, lam, U, _, q, L, δ, R.tangent_spectrum hf hi, H,
    R.smooth_flag P ht hf hi (hh.inverse hf hi) H⟩

/-- The two smooth flags, including neutral exponents in each spectrum. -/
theorem ledrappier_young_smooth (ht : Ergodic T μ) (hf : ContMDiff I(d) I(d) 1 T)
    (hi : ContMDiff I(d) I(d) 1 T.symm) {α : ℝ} (hh : ChartHolder d T α) :
    SmoothFormula d μ T ∧ SmoothFormula d μ T.symm ∧ ksEntropy μ T.symm = ksEntropy μ T :=
  ⟨smooth_formula ht hf hi hh, smooth_formula (T := T.symm) (Ergodic.symm (e := T) ht)
    hi hf (hh.inverse hf hi), ksEntropy_symm (T := T) ht.toMeasurePreserving⟩

/-- For general invariant probabilities the regular sets and plaques
are chosen within each ergodic component. -/
theorem ledrappier_young_smooth_integrated (ht : MeasurePreserving T μ μ)
    (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    {α : ℝ} (hh : ChartHolder d T α) :
    IntegratedFormula d μ T ∧ ∀ᵐ x ∂μ,
      let ν := ergodicComponentKernel μ T x
      SmoothFormula d ν T ∧ SmoothFormula d ν T.symm := by
  have H : ∀ᵐ x ∂μ,
      let ν := ergodicComponentKernel μ T x
      SmoothFormula d ν T ∧ SmoothFormula d ν T.symm ∧ ksEntropy ν T.symm = ksEntropy ν T :=
    (ae_ergodic_ergodicComponentKernel ht).mono fun _ hx =>
      ledrappier_young_smooth (T := T) hx hf hi hh
  refine ⟨integrated_of_ae_components ht (exists_uniform_entropy_bound (T := T) hf hi) ?_,
    H.mono fun _ hx => ⟨hx.1, hx.2.1⟩⟩
  exact H.mono fun _ hx => ⟨hx.1.forget, hx.2.1.forget, hx.2.2⟩

end

variable {d : ℕ} {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [ChartedSpace V(d) X] [IsManifold I(d) 2 X] [RiemannianBundle TX(d,X)]
    [IsContinuousRiemannianBundle V(d) TX(d,X)] [IsRiemannianManifold I(d) X]
    {μ : Measure X} [IsProbabilityMeasure μ]

/-- Ergodic C² theorem with differentiable plaques in both time directions. -/
theorem ledrappier_young_smooth_C2 (f : Diffeomorph I(d) I(d) X X 2) (ht : Ergodic f μ) :
    let T := f.toHomeomorph.toMeasurableEquiv
    SmoothFormula d μ T ∧ SmoothFormula d μ T.symm ∧ ksEntropy μ T.symm = ksEntropy μ T :=
  ledrappier_young_smooth (T := f.toHomeomorph.toMeasurableEquiv) ht
    (f.contMDiff.of_le one_le_two) (f.symm.contMDiff.of_le one_le_two)
    (ChartHolder.of_contMDiff f.contMDiff)

/-- Componentwise C² theorem for every invariant probability. -/
theorem ledrappier_young_smooth_integrated_C2 (f : Diffeomorph I(d) I(d) X X 2)
    (ht : MeasurePreserving f μ μ) :
    let T := f.toHomeomorph.toMeasurableEquiv
    IntegratedFormula d μ T ∧ ∀ᵐ x ∂μ,
      let ν := ergodicComponentKernel μ T x
      SmoothFormula d ν T ∧ SmoothFormula d ν T.symm :=
  ledrappier_young_smooth_integrated (T := f.toHomeomorph.toMeasurableEquiv) ht
    (f.contMDiff.of_le one_le_two) (f.symm.contMDiff.of_le one_le_two)
    (ChartHolder.of_contMDiff f.contMDiff)

end LedrappierYoung
