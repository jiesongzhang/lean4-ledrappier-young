import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Determinant growth from the growth of a basis

Continuity of the alternating determinant gives a bound by the product
of the column norms in any fixed basis. The basis-dependent constant
disappears in the exponential rate.
-/

open Filter
open scoped Topology

namespace LedrappierYoung

local notation "V(" m ")" => EuclideanSpace ℝ (Fin m)

variable {m : ℕ} {ι : Type} [Fintype ι]

/-- A column bound valid also for non-orthogonal bases. -/
theorem abs_det_le_prod (b : Module.Basis ι ℝ V(m)) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : V(m) →L[ℝ] V(m),
      |LinearMap.det A.toLinearMap| ≤ C * ∏ i, ‖A (b i)‖ := by
  classical
  have hm : Continuous (fun v : ι → V(m) => b.toMatrix v) := by
    refine continuous_matrix fun i j => ?_
    exact (b.coord i).continuous_of_finiteDimensional.comp (continuous_apply j)
  have hd : Continuous b.det := hm.matrix_det
  obtain ⟨C, hC, hb⟩ := b.det.exists_bound_of_continuous hd
  refine ⟨C, hC, fun A => ?_⟩
  have h := hb (A.toLinearMap ∘ b)
  rw [b.det_comp, b.det_self, mul_one, Real.norm_eq_abs] at h
  exact h

/-- The volume factor is bounded by a constant depending only on the
dimension times the corresponding power of the operator norm. -/
theorem abs_det_le (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : V(m) →L[ℝ] V(m),
      |LinearMap.det A.toLinearMap| ≤ C * ‖A‖ ^ m := by
  let b := EuclideanSpace.basisFun (Fin m) ℝ
  obtain ⟨C, hC, hb⟩ := abs_det_le_prod b.toBasis
  refine ⟨C, hC, fun A => (hb A).trans (mul_le_mul_of_nonneg_left ?_ hC.le)⟩
  calc
    _ ≤ ∏ _i : Fin m, ‖A‖ := by
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
      change ‖A (b i)‖ ≤ ‖A‖
      simpa only [b.norm_eq_one, mul_one] using A.le_opNorm (b i)
    _ = ‖A‖ ^ m := by simp

/-- Whenever the determinant and column rates exist, the determinant
rate is at most the sum of all column rates. -/
theorem determinant_rate (b : Module.Basis ι ℝ V(m)) (A : ℕ → V(m) →L[ℝ] V(m))
    (a : ι → ℝ) (h : ℝ) (hdet : ∀ n, LinearMap.det (A n).toLinearMap ≠ 0)
    (hrate : ∀ i, Tendsto (fun n => Real.log ‖A n (b i)‖ / (n : ℝ)) atTop (𝓝 (a i)))
    (hlim : Tendsto (fun n => Real.log |LinearMap.det (A n).toLinearMap| / (n : ℝ))
      atTop (𝓝 h)) :
    h ≤ ∑ i, a i := by
  obtain ⟨C, hC, hb⟩ := abs_det_le_prod b
  have hsum : Tendsto (fun n => ∑ i, Real.log ‖A n (b i)‖ / (n : ℝ))
      atTop (𝓝 (∑ i, a i)) :=
    tendsto_finsetSum Finset.univ fun i _ => hrate i
  have ht := ((tendsto_const_nhds (x := Real.log C)).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))).add hsum
  rw [zero_add] at ht
  apply le_of_tendsto_of_tendsto hlim ht
  filter_upwards with n
  have hd := abs_pos.mpr (hdet n)
  have hp : (∏ i, ‖A n (b i)‖) ≠ 0 := by
    intro hzero
    have hpos := hd.trans_le (hb (A n))
    rw [hzero, mul_zero] at hpos
    exact lt_irrefl _ hpos
  have hn : ∀ i ∈ Finset.univ, ‖A n (b i)‖ ≠ 0 :=
    fun i hi hz => hp (Finset.prod_eq_zero hi hz)
  have he := Real.log_le_log hd (hb (A n))
  rw [Real.log_mul hC.ne' hp, Real.log_prod hn] at he
  simpa only [add_div, Finset.sum_div] using div_le_div_of_nonneg_right he (Nat.cast_nonneg n)

end LedrappierYoung
