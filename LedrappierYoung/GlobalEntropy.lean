import LedrappierYoung.GlobalPartition

/-!
# The entropy of an increasing unstable partition

Conditional information can be integrated first on each ergodic
component. Equality of the conditional laws on the fibres identifies
the same integrand for the original probability.
-/

open MeasureTheory ProbabilityTheory ErgodicTheory ErgodicTheory.Entropy Bundle Manifold Set Filter
open InvariantGraphs SmoothDynamics.Frame
open scoped Topology ENNReal

namespace LedrappierYoung

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," X ")" => (fun x : X => TangentSpace I(d) x)

variable {d : ℕ} {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [ChartedSpace V(d) X] [IsManifold I(d) 1 X] [RiemannianBundle TX(d,X)]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X} {Q : Label X}

theorem VolumeFormula.unstable_entropy (H : VolumeFormula d μ T)
    (ht : MeasurePreserving T μ μ)
    (hQ : ∀ χ, LeastPositive d μ T χ → LeafPartition μ T.toEquiv χ Q)
    (hinc : Q.alg ≤ MeasurableSpace.comap T Q.alg) :
    (PartialEntropy.value Q.alg μ T : EReal) = ksEntropy μ T := by
  obtain ⟨k, _, _, _, q, _, _, F⟩ := H
  by_cases hq : q = 0
  · have hz : ksEntropy μ T = 0 := by
      rw [← F.flag.endpoint, hq]
      exact EReal.coe_zero
    have hs := PartialEntropy.oneStep_value Q.le hinc ht (by simp [hz])
    refine le_antisymm (PartialEntropy.oneStep_le_ksEntropy Q.le hinc ht hs) ?_
    rw [hz]
    exact EReal.coe_nonneg.mpr (PartialEntropy.oneStep_nonneg hs)
  · have hk := F.flag.length
    let i : Fin k := ⟨q - 1, by omega⟩
    have hlast : i.val+1 = q := by dsimp [i]; omega
    have hj := (F.flag.positive i).mpr (by omega)
    rw [F.flag.leaf_partial ht hj (hQ _ (F.least_positive hlast)) hinc, hlast]
    exact F.flag.endpoint

theorem UnstablePartition.entropy (hQ : UnstablePartition d μ T Q)
    (ht : MeasurePreserving T μ μ) (H : IntegratedVolume d μ T)
    (hinc : Q.alg ≤ MeasurableSpace.comap T Q.alg) :
    (PartialEntropy.value Q.alg μ T : EReal) = ksEntropy μ T := by
  obtain ⟨⟨h, _, _, he, _, hv⟩, _, _, _, _, hvol, _⟩ := H
  have hs := PartialEntropy.oneStep_value Q.le hinc ht
    (show ksEntropy μ T ≠ ⊤ by rw [hv]; exact EReal.coe_ne_top _)
  let I (x : X) := Real.log ((Q.law μ x).real {y | Q.l (T y) = Q.l (T x)})
  obtain ⟨_, hi, hI⟩ := hs.information Q.le (Q.meas.comp ht.measurable)
    MeasurableSpace.comap_comp.symm
  change Integrable I μ at hi
  change (∫ x, I x ∂μ) = _ at hI
  have hall := component_law (Q := Q) (T := T) (ae_component_eq_of_asymptotic (Q := Q) ht hQ.1)
  have hc := condExp_ae_eq_integral_condExpKernel (MeasurableSpace.invariants_le T) hi
  have hcond : μ[I | MeasurableSpace.invariants T] =ᵐ[μ] fun x => -h x := by
    refine hc.trans ?_
    filter_upwards [hall, he, hvol, hQ.2] with x hx he' hv' hQ'
    let ν := ergodicComponentKernel μ T x
    have hp : MeasurePreserving T ν ν := he'.1.toMeasurePreserving
    have hs' := PartialEntropy.oneStep_value Q.le hinc hp
      (show ksEntropy ν T ≠ ⊤ by rw [show ksEntropy ν T = _ from he'.2.2.1]; exact EReal.coe_ne_top _)
    have hval := EReal.coe_eq_coe_iff.mp
      ((hv'.1.unstable_entropy hp hQ' hinc).trans he'.2.2.1)
    change (∫ y, I y ∂ν) = -h x
    rw [← hval, ← (hs'.information Q.le (Q.meas.comp ht.measurable)
      MeasurableSpace.comap_comp.symm).2.2]
    refine integral_congr_ae ?_
    filter_upwards [hx] with y hy
    exact congrArg (fun ρ : Measure X => Real.log (ρ.real {z | Q.l (T z) = Q.l (T y)})) hy
  have hi' := integral_congr_ae hcond
  rw [integral_condExp (MeasurableSpace.invariants_le T), hI, integral_neg] at hi'
  rw [hv, neg_inj.mp hi']

end LedrappierYoung
