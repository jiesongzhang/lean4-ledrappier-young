import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
# Realizing a compressed determinant in the ambient space

Use the projection onto the kernel of a left inverse as the constant
term of an affine expression in the ambient operator. Both coefficients
have norm bounded independently of the dimensions.
-/

namespace LedrappierYoung

local notation "V(" n ")" => EuclideanSpace ℝ (Fin n)

variable {d m : ℕ}

private theorem det_id_add_comp_comm (i : V(m) →ₗ[ℝ] V(d)) (u : V(d) →ₗ[ℝ] V(m)) :
    LinearMap.det (LinearMap.id + i.comp u) = LinearMap.det (LinearMap.id + u.comp i) := by
  let e := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let f := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  rw [← LinearMap.det_toMatrix e, ← LinearMap.det_toMatrix f, map_add, map_add,
    LinearMap.toMatrix_id, LinearMap.toMatrix_id, LinearMap.toMatrix_comp e f e,
    LinearMap.toMatrix_comp f e f]
  exact Matrix.det_one_add_mul_comm _ _

/-- Write the determinant of a compression as an ambient determinant with
uniformly bounded coefficients. This includes the zero-dimensional case. -/
theorem volume_compression (A : V(d) →L[ℝ] V(d)) (i : V(m) →L[ℝ] V(d))
    (p q : V(d) →L[ℝ] V(m)) (hi : ‖i‖ ≤ 1) (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1)
    (hpi : ∀ v, p (i v) = v) :
    ∃ B C : V(d) →L[ℝ] V(d), ‖B‖ ≤ 2 ∧ ‖C‖ ≤ 2 ∧
      LinearMap.det (B.comp A + C).toLinearMap =
        LinearMap.det (q.comp (A.comp i)).toLinearMap := by
  let B := i.comp q
  let C := ContinuousLinearMap.id ℝ V(d) - i.comp p
  have hcomp (f : V(d) →L[ℝ] V(m)) (hf : ‖f‖ ≤ 1) : ‖i.comp f‖ ≤ 1 :=
    (ContinuousLinearMap.opNorm_comp_le i f).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hi).trans hf)
  refine ⟨B, C, (hcomp q hq).trans (by norm_num), ?_, ?_⟩
  · have hid : ‖ContinuousLinearMap.id ℝ V(d)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    exact (norm_sub_le _ _).trans ((add_le_add hid (hcomp p hp)).trans_eq (by norm_num))
  · let u := (q.comp A).toLinearMap - p.toLinearMap
    have hleft : (B.comp A + C).toLinearMap = LinearMap.id + i.toLinearMap.comp u := by
      apply LinearMap.ext
      intro x
      change i (q (A x)) + (x - i (p x)) = x + i (q (A x) - p x)
      rw [map_sub]
      abel
    have hright : (q.comp (A.comp i)).toLinearMap = LinearMap.id + u.comp i.toLinearMap := by
      apply LinearMap.ext
      intro v
      change q (A (i v)) = v + (q (A (i v)) - p (i v))
      rw [hpi]
      abel
    rw [hleft, hright]
    exact det_id_add_comp_comm _ _

end LedrappierYoung
