import LedrappierYoung.KernelUniqueness
import PaperLib.Probability.Ergodic.ErgodicDecomposition

/-!
# Conditional laws inside ergodic components

When sampling from a label fibre preserves the component measure, the same
label kernel disintegrates almost every component. Testing one event at a
time avoids any countability hypothesis on the invariant σ-algebra.
-/

open MeasureTheory ProbabilityTheory Set InvariantGraphs
open SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalTower

namespace LedrappierYoung

variable {X : Type} [mX : MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {Q : Label X} {m : MeasurableSpace X}

/-- Agreement of the conditional measures forces agreement on each fixed
event in the conditioning σ-algebra, up to null sets. -/
private theorem ae_same_event_of_law_constant (hm : m ≤ mX)
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂Q.law μ x, condExpKernel μ m y = condExpKernel μ m x)
    {s : Set X} (hs : MeasurableSet[m] s) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂Q.law μ x, y ∈ s ↔ x ∈ s := by
  let f := s.indicator (fun _ => (1 : ℕ))
  have hf : Measurable[m] f := measurable_const.indicator hs
  have he := ae_same_observation (μ := μ) hm hf
  have hmem (z : X) : f z = 1 ↔ z ∈ s := by
    by_cases hz : z ∈ s <;> simp [f, hz]
  filter_upwards [h, he, ae_ae_condExpKernel Q.le he] with x hxy hx hy
  filter_upwards [hxy, hy] with y hky hy'
  rw [hky] at hy'
  obtain ⟨z, hz, hz'⟩ := (hx.and hy').exists
  rw [← hmem y, ← hmem x, hz'.symm.trans hz]

/-- The tower identity under almost sure preservation of the coarse law. -/
private theorem bind_of_law_constant (hm : m ≤ mX)
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂Q.law μ x, condExpKernel μ m y = condExpKernel μ m x) :
    ∀ᵐ x ∂μ, (condExpKernel μ m x).bind (condExpKernel μ Q.alg) = condExpKernel μ m x := by
  let K := (condExpKernel μ Q.alg).comap id (measurable_id'' Q.le)
  apply ae_of_ae_trim hm
  change ⇑(K ∘ₖ condExpKernel μ m) =ᵐ[μ.trim hm] ⇑(condExpKernel μ m)
  apply Kernel.ae_eq_of_compProd_eq
  refine Measure.ext_prod fun {s t} hs ht => ?_
  rw [Measure.compProd_apply_prod hs ht, Measure.compProd_apply_prod hs ht,
    ← Measure.bind_apply ht (K ∘ₖ condExpKernel μ m).aemeasurable,
    ← Measure.bind_apply ht (condExpKernel μ m).aemeasurable,
    ← Measure.comp_assoc, comp_restrict_trim hm hs,
    Measure.bind_apply ht K.aemeasurable, Measure.restrict_apply ht]
  have hs' : MeasurableSet s := hm s hs
  change (∫⁻ y in s, Q.law μ y t ∂μ) = μ (t ∩ s)
  rw [← lintegral_indicator hs', ← (Q.disintegration μ).total _ (ht.inter hs')]
  apply lintegral_congr_ae
  filter_upwards [ae_same_event_of_law_constant (Q := Q) hm h hs] with x hx
  by_cases hxs : x ∈ s
  · rw [indicator_of_mem hxs]
    apply measure_congr
    filter_upwards [hx] with y hy
    exact (and_iff_left (hy.mpr hxs)).symm
  · rw [indicator_of_notMem hxs, eq_comm, measure_eq_zero_iff_ae_notMem]
    filter_upwards [hx] with y hy
    exact fun hy' => hxs (hy.mp hy'.2)

/-- A label whose conditional sample preserves a given conditional measure
induces the same laws after passing to almost every such measure. -/
theorem law_eq_conditional_law (hm : m ≤ mX)
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂Q.law μ x, condExpKernel μ m y = condExpKernel μ m x) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂condExpKernel μ m x, Q.law μ y = Q.law (condExpKernel μ m x) y := by
  have hk := (condExpKernel μ Q.alg).measurable.mono Q.le le_rfl
  have he := ae_ae_condExpKernel hm (ae_same_label (μ := μ) Q.meas)
  filter_upwards [bind_of_law_constant (Q := Q) hm h, he] with x hx hs
  refine eq_law_of_mixture (μ := condExpKernel μ m x) (L := Q) (condExpKernel μ Q.alg) ?_ hs
  intro s hS
  exact (congrArg (fun ν : Measure X => ν s) hx.symm).trans
    (Measure.bind_apply hS hk.aemeasurable)

/-- Disintegrating along a label commutes with ergodic decomposition if
the component measure is almost surely constant along the label fibres. -/
theorem component_law {T : X → X}
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂Q.law μ x, ergodicComponentKernel μ T y = ergodicComponentKernel μ T x) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂ergodicComponentKernel μ T x,
      Q.law μ y = Q.law (ergodicComponentKernel μ T x) y :=
  law_eq_conditional_law (μ := μ) (Q := Q) (MeasurableSpace.invariants_le T) h

end LedrappierYoung
