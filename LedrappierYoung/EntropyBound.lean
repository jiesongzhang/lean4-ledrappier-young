import LedrappierYoung.NeutralFormula

/-!
# A uniform entropy bound for ergodic components

A single frame gives a uniform upper bound on every realized tangent
rate. Summing the multiplicities in Ruelle's inequality costs at most
the dimension of the manifold, independently of the measure.
-/

noncomputable section

open MeasureTheory ErgodicTheory ErgodicTheory.Entropy Bundle Manifold Filter
open SmoothDynamics.Frame SmoothDynamics.GrowthTransport SmoothDynamics.MatrixFlags
open scoped Matrix.Norms.L2Operator Topology

namespace LedrappierYoung

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," X ")" => (fun x : X => TangentSpace I(d) x)

private theorem forward_rate_le_log {d : ℕ} {X : Type} [MeasurableSpace X]
    {T : X ≃ᵐ X} {A : X → Matrix (Fin d) (Fin d) ℝ} {x : X} {v : V(d)} {r B : ℝ}
    (hB : 1 ≤ B) (hA : ∀ y, ‖A y‖ ≤ B) (hv : v ≠ 0)
    (hr : HasRate (forward A T x v) r) : r ≤ Real.log B := by
  have hb : 0 < B := zero_lt_one.trans_le hB
  have hp : HasRate (fun n : ℕ => B ^ n) (Real.log B) := by
    refine ⟨.of_forall fun _ => pow_pos hb _, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Real.log_pow, inv_mul_cancel_left₀ (Nat.cast_pos.mpr hn).ne']
  have hc (n : ℕ) (y : X) : ‖cocycle A T n y‖ ≤ B ^ n := by
    induction n generalizing y with
    | zero =>
      rw [cocycle_zero, pow_zero, ← Matrix.l2_opNorm_toEuclideanCLM, map_one]
      exact ContinuousLinearMap.norm_id_le
    | succ n ih =>
      rw [cocycle_succ, pow_succ]
      exact (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul (ih _) (hA y) (norm_nonneg _) (pow_nonneg hb.le n))
  refine hr.le_of_bounded hp (norm_pos_iff.mpr hv) (.of_forall fun n => ?_)
  rw [forward, mul_comm]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [Matrix.l2_opNorm_toEuclideanCLM]
  exact mul_le_mul_of_nonneg_right (hc n x) (norm_nonneg _)

variable {d : ℕ} {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [ChartedSpace V(d) X] [IsManifold I(d) 1 X] [RiemannianBundle TX(d,X)]
    [IsContinuousRiemannianBundle V(d) TX(d,X)] [IsRiemannianManifold I(d) X]
    {T : X ≃ᵐ X}

/-- The derivative bound controls the positive Lyapunov sum with
full multiplicities, uniformly over the invariant probabilities. -/
theorem exists_uniform_spectrum_bound (hf : ContMDiff I(d) I(d) 1 T)
    (hi : ContMDiff I(d) I(d) 1 T.symm) :
    ∃ C : ℝ, ∀ (ν : Measure X) [IsProbabilityMeasure ν] {k : ℕ} {U : Set X} {lam : Fin k → ℝ}
      {W : ∀ x : X, Fin k → Submodule ℝ (TangentSpace I(d) x)},
      TangentSpectrum ν T U lam W → ∀ x ∈ U,
        (∑ j : Fin k with 0 < lam j, lam j * Module.finrank ℝ (W x j)) ≤ C := by
  obtain ⟨a, _, _, _⟩ := choose_metric_patches (d := d) (X := X)
  obtain ⟨K, hK⟩ := generator_bound a hf hi
  let B := max 1 K
  have hB : 1 ≤ B := le_max_left _ _
  refine ⟨Real.log B * d, ?_⟩
  intro ν _ k U lam W S x hx
  have R := S.rates x hx
  have hrate (j : Fin k) : lam j ≤ Real.log B := by
    obtain ⟨v, hv, hr, _⟩ := R.realized j
    have semi : Function.Semiconj id T T := fun _ => rfl
    have hm := (forward_rate_iff a hf (T := T) semi x v (lam j)).mpr hr
    exact forward_rate_le_log hB (fun y => (hK y).1.trans (le_max_right _ _))
      ((map_ne_zero_iff (a.e x) (a.e x).injective).mpr hv) hm
  have hdim : ∑ j, Module.finrank ℝ (W x j) = d := by
    have h := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top (W x)).mpr
      ⟨R.indep, R.total⟩
    have e := LinearEquiv.ofBijective (DirectSum.coeLinearMap (W x)) h
    rw [← Module.finrank_directSum, e.finrank_eq, (a.e x).toLinearEquiv.finrank_eq,
      finrank_euclideanSpace_fin]
  calc
    _ ≤ ∑ j : Fin k with 0 < lam j, Real.log B * Module.finrank ℝ (W x j) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hrate j) (by positivity)
    _ ≤ Real.log B * (d : ℝ) := by
      rw [← Finset.mul_sum, ← Nat.cast_sum]
      apply mul_le_mul_of_nonneg_left _ (Real.log_nonneg hB)
      exact Nat.cast_le.mpr ((Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)).trans hdim.le)

/-- The same finite constant bounds the entropy of every probability
measure for which the entropy and dimension formula holds. -/
theorem exists_uniform_entropy_bound (hf : ContMDiff I(d) I(d) 1 T)
    (hi : ContMDiff I(d) I(d) 1 T.symm) :
    ∃ C : ℝ, ∀ (ν : Measure X) [IsProbabilityMeasure ν],
      EntropyDimensionFormula d ν T → ksEntropy ν T ≤ (C : EReal) := by
  obtain ⟨C, hC⟩ := exists_uniform_spectrum_bound (T := T) hf hi
  refine ⟨C, ?_⟩
  rintro ν _ ⟨k, lam, U, W, q, L, δ, S, F⟩
  obtain ⟨x, hx⟩ := S.full.exists
  exact (F.ruelle x hx).1.trans (EReal.coe_le_coe_iff.mpr (hC ν S x hx))

end LedrappierYoung
