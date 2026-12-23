module

public import InvariantGraphs.ConditionalLaw
public import InvariantGraphs.Entropy

/-! # Conditional label experiments from a measurable label -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace InvariantGraphs

variable {X Y : Type} {𝒜 : MeasurableSpace X} [mX : MeasurableSpace X]
  [StandardBorelSpace X] [mY : MeasurableSpace Y] [StandardBorelSpace Y]
  {μ : Measure X} [IsFiniteMeasure μ]

/-- Given any measurable label ℓ, evaluate the conditional kernel on its fibers.
The observed mass is measurable by taking sections of the equality relation. -/
noncomputable def LabelExperiment.ofCondExpKernel (h𝒜 : 𝒜 ≤ mX) (l : X → Y)
    (hl : Measurable l) : LabelExperiment μ where
  Y := Y
  label := l
  mass x y := (condExpKernel μ 𝒜 x).real {z | l z = y}
  subprob := by
    refine ae_of_all _ fun x S => ?_
    have h := sum_measureReal_preimage_singleton (μ := condExpKernel μ 𝒜 x) S
      (f := l) (fun y _ => hl (measurableSet_singleton y))
    exact h.le.trans measureReal_le_one
  measurable := by
    let κ := (condExpKernel μ 𝒜).comap id (measurable_id'' h𝒜)
    have ht : MeasurableSet {p : X × X | l p.2 = l p.1} :=
      measurableSet_eq_fun (hl.comp measurable_snd) (hl.comp measurable_fst)
    exact (Kernel.measurable_kernel_prodMk_left (κ := κ) ht).ennreal_toReal

omit [StandardBorelSpace Y] in
/-- Conditional probabilities given the label are constant on every label fiber.
The chosen kernel is measurable for the pullback σ-algebra itself. -/
theorem condExpKernel_constant (l : X → Y) (x y : X) (hxy : l x = l y) :
    condExpKernel μ (mY.comap l) x = condExpKernel μ (mY.comap l) y := by
  ext s hs
  let f := fun z => condExpKernel μ (mY.comap l) z s
  have hf : Measurable[mY.comap l] f := measurable_condExpKernel hs
  obtain ⟨t, _, ht⟩ := hf (measurableSet_singleton (f y))
  change f x ∈ ({f y} : Set _)
  change x ∈ f ⁻¹' ({f y} : Set _)
  rw [← ht, Set.mem_preimage, hxy, ← Set.mem_preimage, ht]
  exact rfl

end InvariantGraphs
