module

public import Mathlib.Tactic.FieldSimp
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! # Conditional laws -/

open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal

namespace InvariantGraphs

section Disintegration

variable {X : Type*} [MeasurableSpace X]

/-- The disintegration and consistency identities. -/
structure ConditionalLaw (μ : Measure X) (σ : X → Measure X) : Prop where
  finite : ∀ x, IsFiniteMeasure (σ x)
  measurable : ∀ A, MeasurableSet A → Measurable (fun x => σ x A)
  total : ∀ A, MeasurableSet A → ∫⁻ x, σ x A ∂μ = μ A
  own : ∀ᵐ x ∂μ, ∀ᵐ y ∂σ x, σ y = σ x

end Disintegration
end InvariantGraphs
