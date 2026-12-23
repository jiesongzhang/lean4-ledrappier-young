module

public import InvariantGraphs.Labels

@[expose] public section

/-! # Partitions represented by measurable labels. -/

open MeasureTheory ProbabilityTheory Metric Filter
open scoped Topology

namespace InvariantGraphs

/-- A measurable partition represented by a standard Borel label. -/
structure Label (X : Type) [MeasurableSpace X] where
  Y : Type
  space : MeasurableSpace Y
  standard : @StandardBorelSpace Y space
  l : X → Y
  meas : @Measurable X Y _ space l

attribute [instance] Label.space Label.standard

namespace Label

variable {X Z : Type} [mX : MeasurableSpace X] [mZ : MeasurableSpace Z] (L : Label X)

abbrev alg := L.space.comap L.l

theorem le : L.alg ≤ mX := L.meas.comap_le

def pull (g : Z → X) (hg : Measurable g) : Label Z :=
  ⟨L.Y, L.space, L.standard, L.l ∘ g, L.meas.comp hg⟩

variable [StandardBorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

noncomputable def law (x : X) : Measure X := condExpKernel μ L.alg x

theorem disintegration : ConditionalLaw μ (L.law μ) :=
  ConditionalLaw.ofCondExpKernel L.le

theorem constant (x y : X) (h : L.l x = L.l y) : L.law μ x = L.law μ y :=
  condExpKernel_constant L.l x y h

noncomputable def exp (B : Label X) : LabelExperiment μ :=
  LabelExperiment.ofCondExpKernel L.le B.l B.meas

end Label

/-- Initialize entropy and dimension profiles at zero. -/
noncomputable def dimProfile (g : ℕ → ℝ) (i : ℕ) : ℝ := if i = 0 then 0 else g i

end InvariantGraphs
