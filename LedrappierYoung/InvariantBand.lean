import LedrappierYoung.BasisCoordinates
import SmoothDynamics.PesinBlocks

/-!
# A block of the matrix cocycle along the full integer orbit

Taking orthonormal coordinates at the destination preserves every
orbit norm, for both signs of time.
-/

open MeasureTheory Set Filter ErgodicTheory
open scoped Topology Matrix.Norms.L2Operator

namespace LedrappierYoung

variable {X : Type} [MeasurableSpace X] {μ : Measure X}
    {m d k : ℕ} {T : X ≃ᵐ X} {A : X → Matrix (Fin d) (Fin d) ℝ}
    {U : Set X} {K c σ : ℝ}

local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "W" => EuclideanSpace ℝ (Fin m)
local notation "mat" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)

variable {E : X → Submodule ℝ (EuclideanSpace ℝ (Fin d))}
open SmoothDynamics.PesinBlocks

theorem matrix_apply_measurable (h : Measurable A) :
    Measurable fun p : X × V => mat (A p.1) p.2 := by
  have hm : Measurable fun q : X × (Fin d → ℝ) => (A q.1).mulVec q.2 := by
    have he (i j : Fin d) : Measurable fun N : Matrix (Fin d) (Fin d) ℝ => N i j :=
      (measurable_pi_apply j).comp (measurable_pi_apply i)
    refine measurable_pi_iff.2 fun i => ?_
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum _ fun j _ => (((he i j).comp h).comp measurable_fst).mul
      ((measurable_pi_apply j).comp measurable_snd)
  have ho : Measurable (WithLp.ofLp : V → Fin d → ℝ) :=
    (PiLp.continuous_ofLp 2 fun _ : Fin d => ℝ).measurable
  have ht : Measurable (WithLp.toLp 2 : (Fin d → ℝ) → V) :=
    (PiLp.continuous_toLp 2 fun _ : Fin d => ℝ).measurable
  have hr : (fun p : X × V => mat (A p.1) p.2) =
      fun p : X × V => WithLp.toLp 2 ((A p.1).mulVec (WithLp.ofLp p.2)) := rfl
  rw [hr]
  exact ht.comp (hm.comp (measurable_fst.prodMk (ho.comp measurable_snd)))

theorem matrix_left {L : Matrix (Fin d) (Fin d) ℝ} (h : L.det ≠ 0) (v : V) :
    mat L⁻¹ (mat L v) = v := by
  rw [← mul_apply_eq_comp, ← map_mul, Matrix.nonsing_inv_mul _ (Ne.isUnit h), map_one,
    one_apply_eq_self]

theorem matrix_right {L : Matrix (Fin d) (Fin d) ℝ} (h : L.det ≠ 0) (v : V) :
    mat L (mat L⁻¹ v) = v := by
  rw [← mul_apply_eq_comp, ← map_mul, Matrix.mul_nonsing_inv _ (Ne.isUnit h), map_one,
    one_apply_eq_self]

theorem rank_constant [IsProbabilityMeasure μ] (ht : Ergodic T μ)
    (hA : ∀ x, (A x).det ≠ 0) (hm : MeasurableSubspace E)
    (he : ∀ᵐ x ∂μ, Submodule.map (mat (A x)).toLinearMap (E x) = E (T x)) :
    ∃ m : ℕ, ∀ᵐ x ∂μ, Module.finrank ℝ (E x) = m := by
  refine ht.ae_eq_const_of_ae_eq_comp₀ hm.measurable_finrank.nullMeasurable ?_
  filter_upwards [he] with x hx
  change Module.finrank ℝ (E (T x)) = _
  rw [← hx]
  have hi : Function.Injective (mat (A x)).toLinearMap :=
    (show Function.LeftInverse (mat (A x)⁻¹) (mat (A x)) from matrix_left (hA x)).injective
  exact (Submodule.equivMapOfInjective _ hi (E x)).finrank_eq.symm

structure InvariantBand (T : X ≃ᵐ X) (A : X → Matrix (Fin d) (Fin d) ℝ)
    (U : Set X) (E : X → Submodule ℝ V) (m : ℕ) : Prop where
  meas : Measurable A
  det : ∀ x, (A x).det ≠ 0
  set : MeasurableSet U
  inv : ∀ x, T x ∈ U ↔ x ∈ U
  rank : ∀ x ∈ U, Module.finrank ℝ (E x) = m
  equiv : ∀ x ∈ U, Submodule.map (mat (A x)).toLinearMap (E x) = E (T x)

namespace InvariantBand

variable (G : InvariantBand T A U E m) {x : X} {v : EuclideanSpace ℝ (Fin d)}
include G

theorem past (hx : x ∈ U) : T.symm x ∈ U := by
  rwa [← G.inv, T.apply_symm_apply]

theorem forward (hx : x ∈ U) (hv : v ∈ E x) : mat (A x) v ∈ E (T x) := by
  rw [← G.equiv x hx]
  exact Submodule.mem_map_of_mem hv

theorem backward (hx : x ∈ U) (hv : v ∈ E x) :
    mat (backwardGen A T x) v ∈ E (T.symm x) := by
  have h := G.equiv _ (G.past hx)
  rw [T.apply_symm_apply] at h
  rw [← h] at hv
  obtain ⟨u, hu, rfl⟩ := hv
  change mat (A (T.symm x))⁻¹ (mat (A (T.symm x)) u) ∈ _
  rwa [matrix_left (G.det _)]

theorem transport (hx : x ∈ U) (hv : v ∈ E x) (j : ℤ) :
    orbit T j x ∈ U ∧ mat (cocycleZ A T j x) v ∈ E (orbit T j x) := by
  induction j using Int.induction_on generalizing x v with
  | zero =>
    simpa only [orbit, zpow_zero, Equiv.Perm.one_apply, cocycleZ_zero, map_one,
      one_apply_eq_self] using And.intro hx hv
  | succ j ih =>
    have ho : orbit T 1 x = T x := by rw [orbit, zpow_one]; rfl
    rw [orbit_add, ho, cocycleZ_add_one G.det, map_mul, mul_apply_eq_comp]
    exact ih ((G.inv _).mpr hx) (G.forward hx hv)
  | pred j ih =>
    have ho : orbit T (-1) x = T.symm x := by rw [orbit, zpow_neg, zpow_one]; rfl
    rw [cocycleZ_sub_one G.det, map_mul, mul_apply_eq_comp, sub_eq_add_neg, orbit_add, ho]
    exact ih (G.past hx) (G.backward hx hv)

end InvariantBand
end LedrappierYoung
