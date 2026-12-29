import LedrappierYoung.MixedDisks
import LedrappierYoung.NeutralFormula

/-!
# The two-sided entropy and dimension formula for all tangent spectra

The proof uses the same tangent splitting to choose the terminal cutoff
and to identify all the multiplicities of the flag. In the presence of
a zero exponent the cutoff lies strictly between zero and the slowest
positive exponent. No spectral or entropy hypothesis is imposed.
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

/-- Build the flag for a prescribed regular splitting, so its geometric
and measure-theoretic conclusions refer to exactly the same spaces. -/
theorem RegularSplitting.unstable_flag {k : ℕ} {a : Choice d X} {O : X → Set X} {B : ℝ}
    {U : Set X} {lam : Fin k → ℝ} {E : Fin k → X → Submodule ℝ V(d)}
    {rank : Finset (Fin k) → ℕ} (R : RegularSplitting μ T (gen a T) U k lam E rank)
    (P : MetricPatches a O B) (ht : Ergodic T μ)
    (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    {α : ℝ} (hh : ChartHolder d T α) :
    ∃ q L δ, UnstableFlag μ T U lam (fun x i => tangentBand a x (E i x)) q L δ := by
  rcases (ksEntropy_nonneg ht.toMeasurePreserving).eq_or_lt with hz | hp
  · obtain ⟨q, hq⟩ := R.zero_flag P ht hf hi (hh.inverse hf hi) hz.symm
    exact ⟨q, _, _, hq⟩
  have hpos := (R.both_signs P ht hf hi hh hp).1
  have hg := hh.inverse hf hi
  by_cases hzero : ∃ j, lam j = 0
  · obtain ⟨j, hj⟩ := hzero
    obtain ⟨D, p, g, L, M, u, hP, hF, hu, hball⟩ := Atlas.manifold_atlas P hi hg
    obtain ⟨K, hK⟩ := generator_bound a hf hi
    rw [← inverse_generator a hf hi] at hF
    obtain ⟨m, w, H⟩ := R.mixed_disks ht hf.continuous hi.continuous hK hP hF hu hball hpos hj
    exact R.tangent_flag_at hi.continuous H
  · obtain ⟨m, w, H⟩ := R.manifold_disks P ht hf hi hg hpos (not_exists.mp hzero)
    exact R.tangent_flag hi.continuous H

variable [IsContinuousRiemannianBundle V(d) TX(d,X)] [IsRiemannianManifold I(d) X]

/-- All positive rates and their exact conditional dimensions, including
the case when expansion, contraction and neutral growth coexist. -/
theorem entropy_dimension_all_spectra (ht : Ergodic T μ)
    (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    {α : ℝ} (hh : ChartHolder d T α) :
    EntropyDimensionFormula d μ T := by
  obtain ⟨a, O, B, P⟩ := choose_metric_patches (d := d) (X := X)
  obtain ⟨k, lam, E, rank, U, R⟩ := derivative_splitting a ht hf hi
  obtain ⟨q, L, δ, hflag⟩ := R.unstable_flag P ht hf hi hh
  exact ⟨k, lam, U, _, q, L, δ, R.tangent_spectrum hf hi, hflag⟩

/-- Positive-rate flags in both time directions for every ergodic
invariant probability. The tangent spectra retain all neutral rates. -/
theorem ledrappier_young_all_spectra (ht : Ergodic T μ)
    (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    {α : ℝ} (hh : ChartHolder d T α) :
    TwoSidedFormula d μ T :=
  ⟨entropy_dimension_all_spectra ht hf hi hh,
   entropy_dimension_all_spectra (T := T.symm) (Ergodic.symm (e := T) ht)
     hi hf (hh.inverse hf hi), ksEntropy_symm (T := T) ht.toMeasurePreserving⟩

end

variable {d : ℕ} {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [ChartedSpace V(d) X] [IsManifold I(d) 2 X] [RiemannianBundle TX(d,X)]
    [IsContinuousRiemannianBundle V(d) TX(d,X)] [IsRiemannianManifold I(d) X]
    {μ : Measure X} [IsProbabilityMeasure μ]

/-- C² diffeomorphisms of compact Riemannian manifolds without boundary,
in every finite dimension. -/
theorem ledrappier_young_ergodic_C2 (f : Diffeomorph I(d) I(d) X X 2) (ht : Ergodic f μ) :
    TwoSidedFormula d μ f.toHomeomorph.toMeasurableEquiv :=
  ledrappier_young_all_spectra (T := f.toHomeomorph.toMeasurableEquiv) ht
    (f.contMDiff.of_le one_le_two) (f.symm.contMDiff.of_le one_le_two)
    (ChartHolder.of_contMDiff f.contMDiff)

end LedrappierYoung
