import LedrappierYoung.LogJacobian
import LedrappierYoung.DeterminantRate

/-!
# Integrability of the logarithmic Jacobian on an invariant band

Evaluation on the standard basis suffices for measurability. A uniform
bound on the ambient map and its inverse controls both signs of the
logarithmic Jacobian, since the chosen frames are orthonormal.
-/

open MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace LedrappierYoung.RegularSplitting

variable {X : Type} [MeasurableSpace X] {μ : Measure X}
    {d k : ℕ} {T : X ≃ᵐ X} {A : X → Matrix (Fin d) (Fin d) ℝ}
    {U : Set X} {lam : Fin k → ℝ} {rank : Finset (Fin k) → ℕ}
    {E : Fin k → X → Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    (R : RegularSplitting μ T A U k lam E rank) (I : Finset (Fin k))

local notation "Mdl" I:max => EuclideanSpace ℝ (Fin (rank I))

/-- The determinant depends measurably on the moving frame columns. -/
theorem measurable_logJac : Measurable (R.logJac I) := by
  let b := (EuclideanSpace.basisFun (Fin (rank I)) ℝ).toBasis
  let f (x : X) := (R.step I (T x)).symm.toContinuousLinearMap.toLinearMap
  have hf : Measurable (fun x => f x ∘ b) := by
    refine measurable_pi_iff.mpr fun i => ?_
    exact (R.symm_measurable I).comp (T.measurable.prodMk (measurable_const (a := b i)))
  have hm : Continuous (fun v : Fin (rank I) → Mdl I => b.toMatrix v) := by
    refine continuous_matrix fun i j => ?_
    exact (b.coord i).continuous_of_finiteDimensional.comp (continuous_apply j)
  have hd : Continuous b.det := hm.matrix_det
  have hdet : Measurable (fun x => LinearMap.det (f x)) := by
    have h : Measurable (fun x => b.det (f x ∘ b)) := hd.measurable.comp hf
    simpa only [b.det_comp, b.det_self, mul_one] using h
  unfold logJac
  simp only [Real.log_abs]
  exact hdet.log

/-- Uniform two-sided bounds on the ambient cocycle imply integrability
on every band, including the zero-dimensional one. -/
theorem integrable_logJac [IsProbabilityMeasure μ] {K : ℝ} (hk : 1 ≤ K)
    (hK : ∀ x ∈ U, ‖A x‖ ≤ K ∧ ‖(A x)⁻¹‖ ≤ K) :
    Integrable (R.logJac I) μ := by
  obtain ⟨C, hC, hdet⟩ := abs_det_le (rank I)
  have hb (g : Mdl I ≃L[ℝ] Mdl I) (hg : ‖g.toContinuousLinearMap‖ ≤ K) :
      Real.log |LinearMap.det g.toContinuousLinearMap.toLinearMap| ≤ Real.log (C * K ^ rank I) := by
    have hn : LinearMap.det g.toContinuousLinearMap.toLinearMap ≠ 0 :=
      g.toLinearEquiv.isUnit_det'.ne_zero
    exact Real.log_le_log (abs_pos.mpr hn) ((hdet g.toContinuousLinearMap).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hg _) hC.le))
  refine Integrable.of_bound (R.measurable_logJac I).aestronglyMeasurable
    (Real.log (C * K ^ rank I)) ?_
  filter_upwards [R.full] with x hx
  have ht := (R.inv x).mpr hx
  have hp := hK _ ((R.band I).past ht)
  have h₁ := (R.frame I).symm_bound (R.band I) ht hp.1 hk
  have h₂ := (R.frame I).step_bound (R.band I) ht hp.2 hk
  have hi : LinearMap.det (R.step I (T x)).symm.toContinuousLinearMap.toLinearMap =
      (LinearMap.det (R.step I (T x)).toContinuousLinearMap.toLinearMap)⁻¹ :=
    (R.step I (T x)).toLinearEquiv.det_coe_symm
  rw [Real.norm_eq_abs, logJac]
  refine abs_le.mpr ⟨?_, hb (R.step I (T x)).symm h₁⟩
  rw [hi, abs_inv, Real.log_inv]
  exact neg_le_neg (hb (R.step I (T x)) h₂)

end LedrappierYoung.RegularSplitting
