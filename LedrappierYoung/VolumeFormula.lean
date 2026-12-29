import LedrappierYoung.UnstableAC
import LedrappierYoung.SpectrumUnique

/-!
# The entropy formula and leafwise volume for smooth diffeomorphisms

The same flag realizes the two Ledrappier–Young formulas. The equality
test can be stated with any realization of the tangent spectrum.
-/

noncomputable section

open MeasureTheory ProbabilityTheory ErgodicTheory ErgodicTheory.Entropy Bundle Manifold Set Filter
open InvariantGraphs InvariantGraphs.LedrappierYoung SmoothDynamics.Frame
open scoped Matrix.Norms.L2Operator

namespace LedrappierYoung

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," X ")" => (fun x : X => TangentSpace I(d) x)

section
variable {d k q : ℕ} {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [ChartedSpace V(d) X] [IsManifold I(d) 1 X] [RiemannianBundle TX(d,X)]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X}
    {U : Set X} {lam : Fin k → ℝ} {W : ∀ x : X, Fin k → Submodule ℝ (TangentSpace I(d) x)}
    {L : ℕ → Label X} {δ : ℕ → ℝ} {i : Fin k} {Q : Label X}

def VolumeFormula (d : ℕ) {X : Type} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [CompactSpace X] [ChartedSpace V(d) X] [IsManifold I(d) 1 X]
    [RiemannianBundle TX(d,X)] (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X) : Prop :=
  ∃ (k : ℕ) (lam : Fin k → ℝ) (U : Set X)
    (W : ∀ x : X, Fin k → Submodule ℝ (TangentSpace I(d) x))
    (q : ℕ) (L : ℕ → Label X) (δ : ℕ → ℝ),
    VolumeFlag μ T U lam W q L δ

theorem VolumeFormula.strong (h : VolumeFormula d μ T) : StrongFormula d μ T := by
  obtain ⟨k, lam, U, W, q, L, δ, H⟩ := h
  obtain ⟨Y, hm, hy, hu, hI, hY⟩ := H.regular
  obtain ⟨x, hx⟩ := H.spectrum.full.exists
  refine ⟨k, lam, U, W, q, L, δ, H.spectrum, H.flag, Y, hm, hy, hu, hI, fun i hi => ?_⟩
  have h := H.levels i hi
  refine ⟨fun y hyy => ⟨(hY i hi y hyy).1, (hY i hi y hyy).2.1⟩, h.1, fun Q hQ => ?_⟩
  have hs := (h.2 x hx).2.2.2 Q hQ
  exact ⟨hs.1, hs.2.1⟩

theorem VolumeFormula.pesin_iff (h : VolumeFormula d μ T)
    (S : TangentSpectrum μ T U lam W) {x : X} (hx : x ∈ U) :
    ksEntropy μ T = ((∑ i : Fin k with 0 < lam i,
      lam i * Module.finrank ℝ (W x i) : ℝ) : EReal) ↔ UnstableAC d μ T := by
  obtain ⟨_, _, _, _, _, _, _, H⟩ := h
  obtain ⟨y, hy⟩ := H.spectrum.full.exists
  rw [S.positive_sum_eq H.spectrum hx hy]
  exact H.pesin_iff hy

variable [IsContinuousRiemannianBundle V(d) TX(d,X)] [IsRiemannianManifold I(d) X]

theorem volume_formula (ht : Ergodic T μ) (hf : ContMDiff I(d) I(d) 1 T)
    (hi : ContMDiff I(d) I(d) 1 T.symm) {α : ℝ} (hh : ChartHolder d T α) :
    VolumeFormula d μ T := by
  obtain ⟨a, O, B, P⟩ := choose_metric_patches (d := d) (X := X)
  obtain ⟨k, lam, E, rank, U, R⟩ := derivative_splitting a ht hf hi
  obtain ⟨q, L, δ, H⟩ := R.unstable_flag P ht hf hi hh
  exact ⟨k, lam, U, _, q, L, δ, R.volume_flag P ht hf hi (hh.inverse hf hi) H⟩

theorem ledrappier_young_volume (ht : Ergodic T μ) (hf : ContMDiff I(d) I(d) 1 T)
    (hi : ContMDiff I(d) I(d) 1 T.symm) {α : ℝ} (hh : ChartHolder d T α) :
    VolumeFormula d μ T ∧ VolumeFormula d μ T.symm ∧ ksEntropy μ T.symm = ksEntropy μ T :=
  ⟨volume_formula ht hf hi hh, volume_formula (T := T.symm) (Ergodic.symm (e := T) ht)
    hi hf (hh.inverse hf hi), ksEntropy_symm (T := T) ht.toMeasurePreserving⟩

end

variable {d : ℕ} {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [ChartedSpace V(d) X] [IsManifold I(d) 2 X] [RiemannianBundle TX(d,X)]
    [IsContinuousRiemannianBundle V(d) TX(d,X)] [IsRiemannianManifold I(d) X]
    {μ : Measure X} [IsProbabilityMeasure μ]

/-- Ergodic C² theorem with subordinate partitions in both time directions. -/
theorem ledrappier_young_volume_C2 (f : Diffeomorph I(d) I(d) X X 2) (ht : Ergodic f μ) :
    let T := f.toHomeomorph.toMeasurableEquiv
    VolumeFormula d μ T ∧ VolumeFormula d μ T.symm ∧ ksEntropy μ T.symm = ksEntropy μ T :=
  ledrappier_young_volume (T := f.toHomeomorph.toMeasurableEquiv) ht
    (f.contMDiff.of_le one_le_two) (f.symm.contMDiff.of_le one_le_two)
    (ChartHolder.of_contMDiff f.contMDiff)

/-- Pesin equality in terms of the derivative spectrum, without a choice of flag. -/
theorem ledrappier_young_partI_C2 (f : Diffeomorph I(d) I(d) X X 2) (ht : Ergodic f μ)
    {k : ℕ} {U : Set X} {lam : Fin k → ℝ}
    {W : ∀ x : X, Fin k → Submodule ℝ (TangentSpace I(d) x)}
    (S : TangentSpectrum μ f.toHomeomorph.toMeasurableEquiv U lam W) {x : X} (hx : x ∈ U) :
    ksEntropy μ f = ((∑ i : Fin k with 0 < lam i,
      lam i * Module.finrank ℝ (W x i) : ℝ) : EReal) ↔
    UnstableAC d μ f.toHomeomorph.toMeasurableEquiv :=
  (ledrappier_young_volume_C2 f ht).1.pesin_iff S hx

end LedrappierYoung
