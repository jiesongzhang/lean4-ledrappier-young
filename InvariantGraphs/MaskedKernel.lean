module

public import ErgodicTheory.Entropy.Conditional.Basic

/-! # Agreement of conditional laws on the part where the information agrees -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace InvariantGraphs

/-- If additional conditioning does not refine the trace on a measurable event,
then both conditional probabilities of a fixed cell agree almost everywhere there. -/
theorem condExpKernel_agree_on {Ω : Type} {C D : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E : Set Ω} (hCD : C ≤ D) (hD : D ≤ mΩ) (hE : MeasurableSet[C] E)
    (htrace : ∀ t, MeasurableSet[D] t → MeasurableSet[C] (t ∩ E))
    (s : Set Ω) (hs : MeasurableSet s) :
    ∀ᵐ x ∂μ, x ∈ E → (condExpKernel μ C x s).toReal = (condExpKernel μ D x s).toReal := by
  have hC := hCD.trans hD
  have hi : Integrable (s.indicator fun _ => (1 : ℝ)) μ :=
    (integrable_const _).indicator hs
  have h : μ⟦s | C⟧ =ᵐ[μ.restrict E] μ⟦s | D⟧ := by
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite' hD ?_ ?_ ?_ ?_ ?_
    · exact fun _ _ _ => integrable_condExp.integrableOn.integrableOn
    · exact fun _ _ _ => integrable_condExp.integrableOn.integrableOn
    · intro t ht _
      rw [Measure.restrict_restrict (hD t ht), setIntegral_condExp hC hi (htrace t ht),
        setIntegral_condExp hD hi (ht.inter (hCD E hE))]
    · exact (stronglyMeasurable_condExp.mono hCD).aestronglyMeasurable
    · exact stronglyMeasurable_condExp.aestronglyMeasurable
  filter_upwards [condExpKernel_ae_eq_condExp (μ := μ) hC hs,
    condExpKernel_ae_eq_condExp (μ := μ) hD hs, (ae_restrict_iff' (hC E hE)).mp h]
    with x hx hy he hxE
  exact hx.trans ((he hxE).trans hy.symm)

end InvariantGraphs
