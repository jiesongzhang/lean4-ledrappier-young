import InvariantGraphs.Partitions
import SmoothDynamics.ConditionalTower
import Mathlib.Probability.Kernel.WithDensity

/-!
# Restricting a leaf measure kernel to a partition

The starting version is measurable in the centre. Restriction by the
measurable label relation preserves s-finiteness. Averaging this kernel
over the conditional law gives a version measurable in the label alone.
The ambient measure need not be s-finite.
-/

open MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel Set InvariantGraphs
open SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalTower
open scoped ENNReal

namespace LedrappierYoung

/-- A measurable family of leaf measures descends to a label-measurable
family of atom measures if almost every conditional sample belongs to
the same leaf. The leaf sets themselves need no measurability assumption. -/
theorem restrict_leaf_kernel {X : Type} [mX : MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {L : Label X} {H : Measure X} {D : X → Set X}
    (hD : ∃ K : Kernel X X, IsSFiniteKernel K ∧ ∀ᵐ x ∂μ, K x = H.restrict (D x))
    (heq : ∀ᵐ x ∂μ, ∀ᵐ y ∂L.law μ x, D y = D x) :
    ∃ V : @Kernel X X L.alg mX, IsSFiniteKernel V ∧
      ∀ᵐ x ∂μ, V x = H.restrict (D x ∩ {y | L.l y = L.l x}) := by
  obtain ⟨K, hK, hk⟩ := hD
  let A (x : X) := {y | L.l y = L.l x}
  have hA (x : X) : MeasurableSet (A x) := measurableSet_eq_fun L.meas measurable_const
  let w (x : X) := (A x).indicator (1 : X → ℝ≥0∞)
  have hw : Measurable (Function.uncurry w) := by
    have he : MeasurableSet {p : X × X | L.l p.2 = L.l p.1} :=
      measurableSet_eq_fun (L.meas.comp measurable_snd) (L.meas.comp measurable_fst)
    exact (show Measurable (1 : X × X → ℝ≥0∞) from measurable_const).indicator he
  let M := K.withDensity w
  let : IsSFiniteKernel M := by
    refine IsSFiniteKernel.withDensity K (f := w) ?_
    intro x y
    unfold w
    by_cases hy : y ∈ A x
    · rw [indicator_of_mem hy]
      exact ENNReal.one_ne_top
    · rw [indicator_of_notMem hy]
      exact ENNReal.zero_ne_top
  have hM (x : X) : M x = (K x).restrict (A x) := by
    unfold M
    rw [Kernel.withDensity_apply K (f := w) hw]
    exact withDensity_indicator_one (hA x)
  refine ⟨M ∘ₖ condExpKernel μ L.alg, inferInstance, ?_⟩
  filter_upwards [heq, ae_ae_condExpKernel L.le hk, ae_same_label (μ := μ) L.meas]
    with x hx hfull hsame
  have he : ⇑M =ᵐ[condExpKernel μ L.alg x] fun _ => H.restrict (D x ∩ A x) := by
    filter_upwards [hx, hfull, hsame] with y hy hyK hyL
    have ha : A y = A x := by unfold A; rw [hyL]
    rw [hM, hyK, hy, ha, Measure.restrict_restrict (hA x), inter_comm]
  change (M ∘ₖ condExpKernel μ L.alg) x = H.restrict (D x ∩ A x)
  rw [Kernel.comp_apply, Measure.bind_congr_right he, Measure.bind_const, measure_univ, one_smul]

end LedrappierYoung
