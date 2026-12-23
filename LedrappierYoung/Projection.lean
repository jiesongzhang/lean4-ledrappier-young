import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Linarith

/-!
# Projections of chords close to a linear subspace

A retraction onto a tangent space gives a lower bound on the length of the
projected chord. The estimate persists under perturbations in operator norm.
No inner product or orthogonality is needed.
-/

namespace LedrappierYoung.Fast

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Projection along an algebraic complement is continuous in finite dimensions. -/
theorem exists_retraction [FiniteDimensional ℝ E] (U : Submodule ℝ E) :
    ∃ P : E →L[ℝ] E, (∀ u ∈ U, P u = u) ∧ ∀ v, P v ∈ U := by
  obtain ⟨V, h⟩ := U.exists_isCompl
  exact ⟨(U.projection V h).toContinuousLinearMap,
    fun _ hu => Submodule.projection_apply_of_mem_left h hu,
    fun v => Submodule.projection_apply_mem h v⟩

/-- A nearby operator retains at least half the length of any chord
sufficiently close to the subspace fixed by the original operator. -/
theorem project_chord {U : Submodule ℝ E} {P Q : E →L[ℝ] E} {v u : E} {t : ℝ}
    (hP : ∀ w ∈ U, P w = w) (hu : u ∈ U)
    (ht : ‖v - u‖ ≤ t * ‖v‖) (hsmall : (1 + ‖P‖) * t ≤ 1 / 4)
    (hclose : dist P Q < 1 / 4) : ‖v‖ ≤ 2 * ‖Q v‖ := by
  have hp := P.le_opNorm (v - u)
  rw [map_sub, hP u hu] at hp
  have h₁ := (norm_sub_norm_le v u).trans ht
  have h₂ := norm_sub_norm_le u (P v)
  rw [norm_sub_rev] at h₂
  have h₃ := h₂.trans (hp.trans (mul_le_mul_of_nonneg_left ht (norm_nonneg P)))
  rw [dist_eq_norm] at hclose
  have h₄ := (P - Q).le_of_opNorm_le hclose.le v
  rw [sub_apply] at h₄
  linarith only [h₁, h₃, (norm_sub_norm_le (P v) (Q v)).trans h₄,
    mul_le_mul_of_nonneg_right hsmall (norm_nonneg v)]

end LedrappierYoung.Fast
