import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# A common projection for two parametrizations

A linear left inverse for one full-rank parametrization is surjective
on their common image. Thus it gives local coordinates for both.
-/

namespace LedrappierYoung

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)

variable {d m : ℕ}

private theorem invertible_of_surjective (A : V(m) →L[ℝ] V(m)) (h : Function.Surjective A) :
    A.IsInvertible := by
  have hb : Function.Bijective A.toLinearMap :=
    ⟨(LinearMap.injective_iff_surjective (f := A.toLinearMap)).mpr h, h⟩
  exact ⟨(LinearEquiv.ofBijective A.toLinearMap hb).toContinuousLinearEquiv, rfl⟩

theorem common_projection (A B : V(m) →L[ℝ] V(d))
    (h : LinearMap.range A.toLinearMap = LinearMap.range B.toLinearMap)
    (hr : Module.finrank ℝ (LinearMap.range A.toLinearMap) = m) :
    ∃ P : V(d) →L[ℝ] V(m), (P.comp A).IsInvertible ∧ (P.comp B).IsInvertible := by
  have hd : Module.finrank ℝ V(m) = Module.finrank ℝ (LinearMap.range A.toLinearMap) := by
    rw [hr, finrank_euclideanSpace_fin]
  have hi : Function.Injective A.toLinearMap.rangeRestrict :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr
      (by
        rintro ⟨y, x, rfl⟩
        exact ⟨x, rfl⟩)
  have hk : LinearMap.ker A.toLinearMap = ⊥ :=
    LinearMap.ker_eq_bot.mpr fun _ _ he => hi (Subtype.ext he)
  obtain ⟨P, hp⟩ := A.toLinearMap.exists_leftInverse_of_injective hk
  have he (x : V(m)) : P (A x) = x := DFunLike.congr_fun hp x
  refine ⟨P.toContinuousLinearMap, invertible_of_surjective _ (fun x => ⟨x, he x⟩),
    invertible_of_surjective _ ?_⟩
  intro x
  have hx : A x ∈ LinearMap.range B.toLinearMap := by rw [← h]; exact ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := hx
  exact ⟨y, (congrArg P hy).trans (he x)⟩

end LedrappierYoung
