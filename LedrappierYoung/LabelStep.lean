import LedrappierYoung.ChartCompare

/-!
# Partial entropy from a finite label refinement

If the next label records exactly the current label and a finite symbol,
the symbol computes the partial entropy. For an ergodic system its words
also give the conditional mass rate. Neither assertion requires the label
itinerary to generate the full measurable space.
-/

open MeasureTheory MeasurableSpace ErgodicTheory.Entropy InvariantGraphs
open SmoothDynamics.ConditionalPlaques SmoothDynamics.GrowthTransport SmoothDynamicsErgodic

namespace LedrappierYoung

variable {X : Type} [MeasurableSpace X]

/-- The next label distinguishes points exactly as the current label and
the finite observation together do. -/
def RefinesBy (T : X ≃ X) (L : Label X) (P : Block X) : Prop :=
  ∀ x y, L.l (T x) = L.l (T y) ↔ P.read x = P.read y ∧ L.l x = L.l y

namespace RefinesBy

variable [StandardBorelSpace X] {T : X ≃ X} {L : Label X} {P : Block X}
    {μ : Measure X} [IsProbabilityMeasure μ]

/-- The fibre identity determines the pulled-back σ-algebra. -/
theorem refinement (H : RefinesBy T L P) (ht : Measurable T) :
    L.alg.comap T = P.space.comap P.read ⊔ L.alg := by
  have hm := P.meas.prodMk L.meas
  have hm' := L.meas.comp ht
  rw [Label.alg, comap_comp, ← comap_prodMk]
  exact le_antisymm
    (Fast.algebra_le hm' hm fun x y he => (H x y).mpr (Prod.mk.inj he))
    (Fast.algebra_le hm hm' fun x y he => Prod.ext ((H x y).mp he).1 ((H x y).mp he).2)

/-- The finite observation attains the supremum of all one-step costs. -/
theorem oneStep (H : RefinesBy T L P) (ht : Measurable T) :
    ConcreteEntropy.OneStep L.alg μ T (condEntropy μ L.alg (symbolPartition μ P.meas).cells) := by
  have he : generatedSigmaAlgebra μ (symbolPartition μ P.meas) = P.space.comap P.read :=
    PartitionBridge.symbol_alg P.meas
  apply PartitionBridge.step_of_partition L.le
  · rw [he, H.refinement ht]
    exact le_sup_left
  · rw [he, H.refinement ht]
    exact le_eventuallyMeasurableSpace

/-- Partial entropy is exactly the conditional entropy of the symbol. -/
theorem entropy (H : RefinesBy T L P) (ht : Measurable T) :
    PartialEntropy.value L.alg μ T = condEntropy μ L.alg (symbolPartition μ P.meas).cells :=
  IsLUB.csSup_eq (H.oneStep ht) PartialEntropy.costs_nonempty

/-- The typical conditional word mass has rate minus the partial entropy. -/
theorem word_rate (H : RefinesBy T L P) (ht : Ergodic T μ) :
    ∀ᵐ x ∂μ, HasRate (fun n => (names ht.measurable P n).mass L.l μ x)
      (-condEntropy μ L.alg (symbolPartition μ P.meas).cells) := by
  have hinc : L.alg ≤ L.alg.comap T := by
    rw [H.refinement ht.measurable]
    exact le_sup_right
  have h := ConcreteEntropy.OneStep.rate ht L.meas hinc (H.oneStep ht.measurable)
  filter_upwards [h, ae_same_label (μ := μ) L.meas] with x hx hsame
  have he : (fun n => (names ht.measurable P n).mass L.l μ x) =
      SmoothDynamics.ConditionalCylinder.mass μ T L.l x := by
    funext n
    unfold Block.mass SmoothDynamics.ConditionalCylinder.mass
    apply measureReal_congr
    filter_upwards [hsame] with y hy using names_iff ht.measurable P H hy n
  rw [he]
  exact hx

end RefinesBy
end LedrappierYoung
