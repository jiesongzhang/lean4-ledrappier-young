import InvariantGraphs.Partitions
import SmoothDynamics.ConditionalTower
import Mathlib.Probability.Kernel.CompProdEqIff

/-!
# Uniqueness of conditional laws from a mixture identity

A Markov kernel measurable in the label and concentrated on its fibres
is the conditional law as soon as its average recovers the measure.
-/

open MeasureTheory ProbabilityTheory Set InvariantGraphs
open SmoothDynamics.ConditionalTower

namespace LedrappierYoung

/-- The equality holds as measures on a single conull set of centres. -/
theorem eq_law_of_mixture {X : Type} [mX : MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {L : Label X} (κ : @Kernel X X L.alg mX)
    [IsMarkovKernel κ] (hμ : ∀ s, MeasurableSet s → μ s = ∫⁻ x, κ x s ∂μ)
    (hs : ∀ᵐ x ∂μ, ∀ᵐ y ∂κ x, L.l y = L.l x) :
    ∀ᵐ x ∂μ, κ x = L.law μ x := by
  apply ae_of_ae_trim L.le
  change ⇑κ =ᵐ[μ.trim L.le] ⇑(condExpKernel μ L.alg)
  apply Kernel.ae_eq_of_compProd_eq
  refine Measure.ext_prod fun {s t} hS ht => ?_
  have hS' : MeasurableSet s := L.le s hS
  have hsat (y x : X) (h : L.l y = L.l x) : y ∈ s ↔ x ∈ s := by
    obtain ⟨u, _, rfl⟩ := hS
    change L.l y ∈ u ↔ L.l x ∈ u
    rw [h]
  rw [Measure.compProd_apply_prod hS ht, Measure.compProd_apply_prod hS ht,
    ← Measure.bind_apply ht (condExpKernel μ L.alg).aemeasurable,
    comp_restrict_trim L.le hS, Measure.restrict_apply ht]
  calc
    _ = ∫⁻ x in s, κ x t ∂μ := by
      rw [← lintegral_trim L.le (κ.measurable_coe ht), ← restrict_trim L.le μ hS]
    _ = μ (t ∩ s) := by
      rw [← lintegral_indicator hS', hμ _ (ht.inter hS')]
      apply lintegral_congr_ae
      filter_upwards [hs] with x hx
      by_cases h : x ∈ s
      · rw [indicator_of_mem h]
        apply measure_congr
        filter_upwards [hx] with y hy
        exact (and_iff_left ((hsat y x hy).mpr h)).symm
      · rw [indicator_of_notMem h, eq_comm, measure_eq_zero_iff_ae_notMem]
        filter_upwards [hx] with y hy
        exact fun hy' => h ((hsat y x hy).mp hy'.2)

end LedrappierYoung
