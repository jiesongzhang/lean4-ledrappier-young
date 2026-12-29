import LedrappierYoung.LogJacobian
import ErgodicTheory.Ergodic.Birkhoff

/-!
# Determinant growth in both time directions

Positive iterates in the moving frames run backwards. Their logarithmic
determinant is the negative Birkhoff sum starting at the predecessor.
Negative iterates give the ordinary forward sum at the current point.
-/

open MeasureTheory Filter ErgodicTheory
open scoped Topology Matrix.Norms.L2Operator

namespace LedrappierYoung.RegularSplitting

variable {X : Type} [MeasurableSpace X] {μ : Measure X}
    {d k : ℕ} {T : X ≃ᵐ X} {A : X → Matrix (Fin d) (Fin d) ℝ}
    {U : Set X} {lam : Fin k → ℝ} {rank : Finset (Fin k) → ℕ}
    {E : Fin k → X → Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    (R : RegularSplitting μ T A U k lam E rank) (I : Finset (Fin k))

private theorem det_zero {x : X} (hx : x ∈ U) :
    LinearMap.det ((R.frame I).iter T A x 0).toLinearMap = 1 := by
  rw [(R.frame I).iter_zero (R.band I) hx]
  exact LinearMap.det_id

private theorem log_step (x : X) :
    Real.log |LinearMap.det (R.step I x).toContinuousLinearMap.toLinearMap| =
      -R.logJac I (T.symm x) := by
  have h : LinearMap.det (R.step I x).symm.toContinuousLinearMap.toLinearMap =
      (LinearMap.det (R.step I x).toContinuousLinearMap.toLinearMap)⁻¹ :=
    (R.step I x).toLinearEquiv.det_coe_symm
  rw [logJac, T.apply_symm_apply, h, abs_inv, Real.log_inv, neg_neg]

/-- Positive frame time records the inverse Jacobians along the past. -/
theorem det_backward {x : X} (hx : x ∈ U) (n : ℕ) :
    LinearMap.det ((R.frame I).iter T A x (n : ℤ)).toLinearMap ≠ 0 ∧
    Real.log |LinearMap.det ((R.frame I).iter T A x (n : ℤ)).toLinearMap| =
      -birkhoffSum T.symm (R.logJac I) n (T.symm x) := by
  induction n generalizing x with
  | zero => simp [R.det_zero I hx]
  | succ n ih =>
    obtain ⟨hn, hb⟩ := ih ((R.band I).past hx)
    have he : ((R.frame I).iter T A x (↑(n + 1 : ℕ) : ℤ)).toLinearMap =
        ((R.frame I).iter T A (T.symm x) (n : ℤ)).toLinearMap.comp
          (R.step I x).toContinuousLinearMap.toLinearMap := by
      apply LinearMap.ext
      intro v
      rw [Nat.cast_add, Nat.cast_one]
      exact ((R.frame I).iter_shift (R.band I) hx (n : ℤ) v).symm
    have hs : LinearMap.det (R.step I x).toContinuousLinearMap.toLinearMap ≠ 0 :=
      (R.step I x).toLinearEquiv.isUnit_det'.ne_zero
    rw [he, LinearMap.det_comp, abs_mul, Real.log_mul (abs_pos.mpr hn).ne' (abs_pos.mpr hs).ne',
      hb, R.log_step I x, birkhoffSum_succ_apply']
    exact ⟨mul_ne_zero hn hs, by ring⟩

/-- Negative frame time records the forward Jacobians. -/
theorem det_forward {x : X} (hx : x ∈ U) (n : ℕ) :
    LinearMap.det ((R.frame I).iter T A x (-(n : ℤ))).toLinearMap ≠ 0 ∧
    Real.log |LinearMap.det ((R.frame I).iter T A x (-(n : ℤ))).toLinearMap| =
      birkhoffSum T (R.logJac I) n x := by
  induction n generalizing x with
  | zero => simp [R.det_zero I hx]
  | succ n ih =>
    have ht := (R.inv x).mpr hx
    obtain ⟨hn, hb⟩ := ih ht
    have he : ((R.frame I).iter T A x (-(↑(n + 1 : ℕ) : ℤ))).toLinearMap =
        ((R.frame I).iter T A (T x) (-(n : ℤ))).toLinearMap.comp
          (R.step I (T x)).symm.toContinuousLinearMap.toLinearMap := by
      apply LinearMap.ext
      intro v
      have hv : (R.frame I).step (R.band I) (T x) ((R.step I (T x)).symm v) = v :=
        (R.step I (T x)).apply_symm_apply v
      have h := (R.frame I).iter_shift (R.band I) ht (-(↑(n + 1 : ℕ) : ℤ))
        ((R.step I (T x)).symm v)
      rw [hv, T.symm_apply_apply, show -(↑(n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by omega] at h
      exact h
    have hs : LinearMap.det (R.step I (T x)).symm.toContinuousLinearMap.toLinearMap ≠ 0 :=
      (R.step I (T x)).symm.toLinearEquiv.isUnit_det'.ne_zero
    rw [he, LinearMap.det_comp, abs_mul, Real.log_mul (abs_pos.mpr hn).ne' (abs_pos.mpr hs).ne',
      hb, birkhoffSum_succ_apply']
    exact ⟨mul_ne_zero hn hs, add_comm _ _⟩

/-- The mean forward log Jacobian is the forward determinant exponent
and the negative of the backward determinant exponent. -/
theorem det_limits [IsProbabilityMeasure μ] (ht : Ergodic T μ)
    (hi : Integrable (R.logJac I) μ) :
    ∀ᵐ x ∂μ,
      (∀ n : ℕ, LinearMap.det ((R.frame I).iter T A x (n : ℤ)).toLinearMap ≠ 0) ∧
      (∀ n : ℕ, LinearMap.det ((R.frame I).iter T A x (-(n : ℤ))).toLinearMap ≠ 0) ∧
      Tendsto (fun n : ℕ =>
        Real.log |LinearMap.det ((R.frame I).iter T A x (n : ℤ)).toLinearMap| / (n : ℝ))
        atTop (𝓝 (-(∫ z, R.logJac I z ∂μ))) ∧
      Tendsto (fun n : ℕ =>
        Real.log |LinearMap.det ((R.frame I).iter T A x (-(n : ℤ))).toLinearMap| / (n : ℝ))
        atTop (𝓝 (∫ z, R.logJac I z ∂μ)) := by
  have ht' : Ergodic T.symm μ := Ergodic.symm (e := T) ht
  have hb := tendsto_birkhoffAverage_ae_integral ht' hi
  filter_upwards [R.full, ht'.toMeasurePreserving.quasiMeasurePreserving.ae hb,
    tendsto_birkhoffAverage_ae_integral ht hi] with x hx hback hforward
  refine ⟨fun n => (R.det_backward I hx n).1, fun n => (R.det_forward I hx n).1,
    hback.neg.congr' ?_, hforward.congr' ?_⟩
  · filter_upwards with n
    change -((n : ℝ)⁻¹ * birkhoffSum T.symm (R.logJac I) n (T.symm x)) = _
    rw [(R.det_backward I hx n).2, neg_div, div_eq_mul_inv, mul_comm]
  · filter_upwards with n
    change (n : ℝ)⁻¹ * birkhoffSum T (R.logJac I) n x = _
    rw [(R.det_forward I hx n).2, div_eq_mul_inv, mul_comm]

end LedrappierYoung.RegularSplitting
