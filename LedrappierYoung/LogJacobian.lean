import LedrappierYoung.SpectralGrowth
import Mathlib.LinearAlgebra.Determinant

/-!
# The one-step log Jacobian of an Oseledets band

The moving step is the backward map, so its inverse based at the
next point gives the forward map from the current orthonormal frame.
-/

open MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace LedrappierYoung.RegularSplitting

variable {X : Type} [MeasurableSpace X] {μ : Measure X}
    {d k : ℕ} {T : X ≃ᵐ X} {A : X → Matrix (Fin d) (Fin d) ℝ}
    {U : Set X} {lam : Fin k → ℝ} {rank : Finset (Fin k) → ℕ}
    {E : Fin k → X → Submodule ℝ (EuclideanSpace ℝ (Fin d))}

noncomputable def logJac (R : RegularSplitting μ T A U k lam E rank)
    (I : Finset (Fin k)) (x : X) : ℝ :=
  Real.log |LinearMap.det ((R.step I (T x)).symm.toContinuousLinearMap).toLinearMap|

end LedrappierYoung.RegularSplitting
