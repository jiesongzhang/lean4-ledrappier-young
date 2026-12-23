import InvariantGraphs
import SmoothDynamicsErgodic.Basic
import ErgodicTheory.Krieger.SMB.Pointwise

/-!
# Conditional information of the next atom

Approximate a standard Borel label by the finite partitions from its canonical
countable generator. This identifies the supremum over finite observations
with the expectation of the information of the realised label.
-/

open SmoothDynamicsErgodic
open MeasureTheory Topology ProbabilityTheory MeasurableSpace Set
open Filter (Tendsto atTop Eventually)
open ErgodicTheory.Entropy ErgodicTheory.Krieger

namespace InvariantGraphs.ConcreteEntropy
noncomputable section

variable {X Y : Type} {A : MeasurableSpace X} [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} {b : X → Y} {h : ℝ}

/-- The canonical sequence suffices for the supremum over finite observations. -/
private theorem isLUB_label (hA : A ≤ mX) (hb : Measurable b)
    (he : mY.comap b = A.comap T) (hs : OneStep A μ T h) :
    IsLUB (range (fun n => condEntropy μ A (finiteLabel μ hb n).cells)) h := by
  let G := fun n => MeasurableSpace.comap b (generateFrom (countablePartition Y n))
  have hmono : Monotone G := monotone_nat_of_le_succ fun n =>
    MeasurableSpace.comap_mono (generateFrom_countablePartition_le_succ Y n)
  have hle : ∀ n, G n ≤ mX := fun n =>
    (MeasurableSpace.comap_mono (generateFrom_countablePartition_le Y n)).trans hb.comap_le
  have hsup : (⨆ n, G n) = A.comap T := by
    dsimp only [G]
    rw [← MeasurableSpace.comap_iSup, iSup_generateFrom,
      generateFrom_iUnion_countablePartition, he]
  constructor
  · rintro _ ⟨n, rfl⟩
    apply hs.bound
    rw [generated_finiteLabel, ← hsup]
    exact le_iSup G n
  · intro k hk
    apply hs.2
    rintro _ ⟨Q, rfl⟩
    have := Q.P.index_nonempty
    have hz := condEntropy_eq_zero_of_ae_measurable (iSup_le hle) Q.P (fun i =>
      le_eventuallyMeasurableSpace _ (show MeasurableSet[⨆ n, G n] (Q.P.cells i) by
        rw [hsup]
        exact Q.coarser _ (measurableSet_generatedSigmaAlgebra_cell Q.P i)))
    have hl := condEntropy_tendsto_iSup G hmono hle Q.P
    rw [hz] at hl
    have ht := (tendsto_const_nhds (x := k)).add hl
    rw [add_zero] at ht
    refine ge_of_tendsto' ht fun n => (reveal hA Q.P (finiteLabel μ hb n)).trans
      (add_le_add (hk ⟨n, rfl⟩) ?_)
    rw [generated_finiteLabel]
    exact condEntropy_mono_of_le le_sup_left (sup_le (hle n) hA) Q.P

/-- Finiteness of the one-step entropy implies that almost every realised
label has positive conditional probability. Its logarithm is integrable and
its mean is the negative of the one-step entropy. No finiteness or countability
of the label space and no ergodicity assumption are needed. -/
theorem OneStep.information (hs : OneStep A μ T h) (hA : A ≤ mX) (hb : Measurable b)
    (he : mY.comap b = A.comap T) :
    (∀ᵐ x ∂μ, 0 < (condExpKernel μ A x).real {y | b y = b x}) ∧
      Integrable (fun x => Real.log ((condExpKernel μ A x).real {y | b y = b x})) μ ∧
      (∫ x, Real.log ((condExpKernel μ A x).real {y | b y = b x}) ∂μ) = -h := by
  exact SmoothDynamicsErgodic.information hA hb (isLUB_label hA hb he hs)

/-- Conditional Shannon–McMillan for an increasing Borel label. Only finite
one-step entropy is needed, not generation or an invertible transformation. -/
theorem OneStep.rate {a : X → Y} (hT : Ergodic T μ) (ha : Measurable a)
    (hinc : mY.comap a ≤ (mY.comap a).comap T) (hs : OneStep (mY.comap a) μ T h) :
    ∀ᵐ x ∂μ, SmoothDynamics.GrowthTransport.HasRate
      (SmoothDynamics.ConditionalCylinder.mass μ T a x) (-h) := by
  exact cylinder_rate hT ha hinc
    (isLUB_label ha.comap_le (ha.comp hT.toMeasurePreserving.measurable)
      MeasurableSpace.comap_comp.symm hs)

end
end InvariantGraphs.ConcreteEntropy
