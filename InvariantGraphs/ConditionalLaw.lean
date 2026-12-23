module

public import InvariantGraphs.Comparison
public import Mathlib.Probability.Kernel.Condexp
public import Mathlib.Probability.Kernel.CompProdEqIff

/-! # Obtaining the disintegration axioms from a conditional expectation kernel -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InvariantGraphs.ConditionalLaw

/-- Equality along a parametrization implies equality of two finite kernels
almost everywhere for the image measure. This avoids any measurability
assumption on the equality predicate on the space of measures. -/
private theorem ae_eq_map_of_agree {X Y Z : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace.CountablyGenerated Y]
    {μ : Measure Z} [IsFiniteMeasure μ] {f : Z → X} (hf : Measurable f)
    (κ η : Kernel X Y) [IsFiniteKernel κ] [IsFiniteKernel η]
    (h : ∀ z, κ (f z) = η (f z)) : κ =ᵐ[μ.map f] η := by
  apply Kernel.ae_eq_of_compProd_eq
  ext s hs
  rw [Measure.compProd_apply hs, Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left (κ := κ) hs) hf,
    lintegral_map (Kernel.measurable_kernel_prodMk_left (κ := η) hs) hf]
  simp_rw [h]

variable {X : Type*} {𝒜 : MeasurableSpace X} [mX : MeasurableSpace X] [StandardBorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ]

/-- Under the joint law of a point and a conditional sample, both points give
the same conditional law. The joint law is the diagonal image of μ when the
first coordinate carries only the conditioning σ-algebra. -/
theorem condExpKernel_own (h𝒜 : 𝒜 ≤ mX) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂condExpKernel μ 𝒜 x, condExpKernel μ 𝒜 y = condExpKernel μ 𝒜 x := by
  apply ae_of_ae_trim h𝒜
  apply Measure.ae_ae_of_ae_compProd (κ := condExpKernel μ 𝒜)
    (p := fun p => condExpKernel μ 𝒜 p.2 = condExpKernel μ 𝒜 p.1)
  rw [compProd_trim_condExpKernel h𝒜]
  have hf : @Measurable (X × X) X (𝒜.prod mX) 𝒜 Prod.fst := measurable_fst
  have hs : @Measurable (X × X) X (𝒜.prod mX) 𝒜 Prod.snd :=
    (measurable_id'' h𝒜).comp measurable_snd
  have hdiag : @Measurable X (X × X) mX (𝒜.prod mX) Function.diag :=
    (measurable_id'' h𝒜).prod measurable_id
  exact @ae_eq_map_of_agree (X × X) X X (𝒜.prod mX) mX mX _ μ _ Function.diag hdiag
    ((condExpKernel μ 𝒜).comap Prod.snd hs)
    ((condExpKernel μ 𝒜).comap Prod.fst hf) _ _ (fun _ => rfl)

/-- A standard Borel finite measure and any sub-σ-algebra supply the four
conditional-law requirements of the dimension comparison. -/
theorem ofCondExpKernel (h𝒜 : 𝒜 ≤ mX) :
    ConditionalLaw μ (fun x => condExpKernel μ 𝒜 x) where
  finite _ := by infer_instance
  measurable _ hs := (measurable_condExpKernel hs).mono h𝒜 le_rfl
  total s hs := by
    rw [← lintegral_trim h𝒜 ((condExpKernel μ 𝒜).measurable_coe hs),
      ← Measure.bind_apply hs (condExpKernel μ 𝒜).aemeasurable,
      condExpKernel_comp_trim h𝒜]
  own := condExpKernel_own h𝒜

end InvariantGraphs.ConditionalLaw
