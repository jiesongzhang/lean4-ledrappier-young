import LedrappierYoung.ObservableSum
import LedrappierYoung.GlobalEntropy
import LedrappierYoung.GlobalConstruction

/-!
# The entropy formula for a general invariant probability

There is a single partition on the original space. Almost every
conditional law for any such partition is absolutely continuous in
the unstable dimension if and only if the integrated entropy bound
is attained. The component flags in both directions are retained.
-/

open MeasureTheory MeasurableSpace ProbabilityTheory ErgodicTheory ErgodicTheory.Entropy Bundle Manifold Set Filter
open InvariantGraphs
open scoped ENNReal

namespace LedrappierYoung

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," X ")" => (fun x : X => TangentSpace I(d) x)

/-- In addition to the component formulas, this constructs both the
dimension function and a global partition witnessing the test. -/
def PesinFormula (d : ℕ) {X : Type} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [CompactSpace X] [ChartedSpace V(d) X] [IsManifold I(d) 1 X]
    [RiemannianBundle TX(d,X)] (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X) : Prop :=
  IntegratedVolume d μ T ∧ (∃ m, UnstableDimension d μ T m) ∧
    (∃ Q, UnstablePartition d μ T Q ∧ WholeUnstableAtoms d μ T Q ∧
      Q.alg ≤ MeasurableSpace.comap T Q.alg ∧
      ‹MeasurableSpace X› ≤ eventuallyMeasurableSpace
        (⨆ n : ℕ, Q.alg.comap (T^[n])) (ae μ)) ∧
    (∀ Q, UnstablePartition d μ T Q → Q.alg ≤ MeasurableSpace.comap T Q.alg →
      (PartialEntropy.value Q.alg μ T : EReal) = ksEntropy μ T) ∧
    ∃ p : X → ℝ, Measurable p ∧ Integrable p μ ∧ (∀ x, p (T x) = p x) ∧
      (∀ᵐ x ∂μ, ∀ᵐ y ∂ergodicComponentKernel μ T x, HasPositiveLyapunovSum d T y (p x)) ∧
      ksEntropy μ T ≤ ((∫ x, p x ∂μ : ℝ) : EReal) ∧
      ∀ m, UnstableDimension d μ T m → ∀ Q, UnstablePartition d μ T Q →
        (ksEntropy μ T = ((∫ x, p x ∂μ : ℝ) : EReal) ↔
          ∀ᵐ y ∂μ, Q.law μ y ≪ (μH[(m y : ℝ)] : Measure X))

section
variable {d : ℕ} {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [ChartedSpace V(d) X] [IsManifold I(d) 1 X] [RiemannianBundle TX(d,X)]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X}

/-- A user-supplied measurable realization of the pointwise sum can be
used directly in the integral. Its integrability follows automatically. -/
theorem PesinFormula.test_pointwise (H : PesinFormula d μ T)
    (ht : MeasurePreserving T μ μ) {p : X → ℝ} (hp : AEMeasurable p μ)
    (hs : ∀ᵐ x ∂μ, HasPositiveLyapunovSum d T x (p x))
    {m : X → ℕ} (hm : UnstableDimension d μ T m) {Q : Label X}
    (hQ : UnstablePartition d μ T Q) :
    Integrable p μ ∧ ksEntropy μ T ≤ ((∫ x, p x ∂μ : ℝ) : EReal) ∧
    (ksEntropy μ T = ((∫ x, p x ∂μ : ℝ) : EReal) ↔
      ∀ᵐ y ∂μ, Q.law μ y ≪ (μH[(m y : ℝ)] : Measure X)) := by
  obtain ⟨hi, hb, he⟩ := H.1.test_pointwise hp hs
  exact ⟨hi, hb, he.trans (hQ.ac_iff ht hm)⟩

theorem ledrappier_young_pesin [IsContinuousRiemannianBundle V(d) TX(d,X)]
    [IsRiemannianManifold I(d) X] (ht : MeasurePreserving T μ μ)
    (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    {α : ℝ} (hh : ChartHolder d T α) : PesinFormula d μ T := by
  obtain ⟨hm, hQ⟩ := exists_unstable_partition (T := T) ht hf hi hh
  have hv := ledrappier_young_volume_integrated (T := T) ht hf hi hh
  refine ⟨hv, hm, hQ, fun _ hq => hq.entropy ht hv, ?_⟩
  obtain ⟨_, p, hp, hpi, hpinv, he, hb, ha⟩ := hv
  exact ⟨p, hp, hpi, hpinv, he.mono fun _ hx => hx.2.2.1, hb,
    fun _ hm' _ hQ' => ha.trans (hQ'.ac_iff ht hm')⟩

end

variable {d : ℕ} {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [ChartedSpace V(d) X] [IsManifold I(d) 2 X] [RiemannianBundle TX(d,X)]
    [IsContinuousRiemannianBundle V(d) TX(d,X)] [IsRiemannianManifold I(d) X]
    {μ : Measure X} [IsProbabilityMeasure μ]

/-- No assumption on entropy, spectrum, dimension or ergodicity. -/
theorem ledrappier_young_pesin_C2 (f : Diffeomorph I(d) I(d) X X 2)
    (ht : MeasurePreserving f μ μ) :
    PesinFormula d μ f.toHomeomorph.toMeasurableEquiv :=
  ledrappier_young_pesin (T := f.toHomeomorph.toMeasurableEquiv) ht
    (f.contMDiff.of_le one_le_two) (f.symm.contMDiff.of_le one_le_two)
    (ChartHolder.of_contMDiff f.contMDiff)

end LedrappierYoung
