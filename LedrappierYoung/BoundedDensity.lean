import LedrappierYoung.WeightedFamily

/-!
# Two-sided bounds for backward distortion densities

A geometric majorant uniform on an atom bounds the log density by the
sum of a geometric series. Thus weighting a finite positive reference
measure preserves finiteness and positivity. All constants may depend
on the centre.
-/

open MeasureTheory ProbabilityTheory Set Filter InvariantGraphs
open scoped ENNReal

namespace LedrappierYoung

variable {X : Type} [mX : MeasurableSpace X] {T : X ≃ᵐ X} {J : X → ℝ}

/-- A geometric bound gives explicit upper and lower bounds for the weight. -/
theorem weight_bounds_of_geometric {x y : X} {C r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (h : ∀ n : ℕ, ‖logWeightSeries T J x y n‖ ≤ C * r ^ n) :
    ENNReal.ofReal (Real.exp (-(C / (1 - r)))) ≤ weight T J x y ∧
      weight T J x y ≤ ENNReal.ofReal (Real.exp (C / (1 - r))) := by
  have hs : ‖∑' n, logWeightSeries T J x y n‖ ≤ C / (1 - r) := by
    rw [div_eq_mul_inv]
    exact tsum_of_norm_bounded ((hasSum_geometric_of_lt_one hr hr').mul_left C) h
  rw [Real.norm_eq_abs] at hs
  obtain ⟨hl, hu⟩ := abs_le.mp hs
  exact ⟨ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hl),
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hu)⟩

section Kernel

variable {L : Label X} {V : @Kernel X X L.alg mX} [IsSFiniteKernel V]

/-- The density bound controls the measures of all subsets at once. -/
theorem weightedFamily_bounds (hJ : Measurable J) {x : X} {D : ℝ}
    (hb : ∀ᵐ y ∂V x, ENNReal.ofReal (Real.exp (-D)) ≤ weight T J x y ∧
      weight T J x y ≤ ENNReal.ofReal (Real.exp D)) :
    ENNReal.ofReal (Real.exp (-D)) • V x ≤ weightedFamily T L V J x ∧
      weightedFamily T L V J x ≤ ENNReal.ofReal (Real.exp D) • V x := by
  rw [weightedFamily_apply hJ, ← withDensity_const, ← withDensity_const]
  exact ⟨withDensity_mono (hb.mono fun _ hy => hy.1),
    withDensity_mono (hb.mono fun _ hy => hy.2)⟩

/-- A uniform geometric bound on each atom supplies summability and both
mass conditions for the weighted reference family. -/
theorem weightedFamily_of_geometric {μ : Measure X} (hJ : Measurable J)
    (hm : ∀ᵐ x ∂μ, V x univ ≠ 0 ∧ V x univ ≠ ∞)
    (hb : ∀ᵐ x ∂μ, ∃ C r : ℝ, 0 ≤ C ∧ 0 ≤ r ∧ r < 1 ∧
      ∀ᵐ y ∂V x, ∀ n : ℕ, ‖logWeightSeries T J x y n‖ ≤ C * r ^ n) :
    (∀ᵐ x ∂μ, ∀ᵐ y ∂V x, Summable (logWeightSeries T J x y)) ∧
    (∀ᵐ x ∂μ, weightedFamily T L V J x univ ≠ 0 ∧ weightedFamily T L V J x univ ≠ ∞) ∧
    (∀ᵐ x ∂μ, ∃ D : ℝ, 0 ≤ D ∧ ∀ᵐ y ∂V x,
      ENNReal.ofReal (Real.exp (-D)) ≤ weight T J x y ∧
      weight T J x y ≤ ENNReal.ofReal (Real.exp D)) := by
  have hd : ∀ᵐ x ∂μ, ∃ D : ℝ, 0 ≤ D ∧ ∀ᵐ y ∂V x,
      ENNReal.ofReal (Real.exp (-D)) ≤ weight T J x y ∧
      weight T J x y ≤ ENNReal.ofReal (Real.exp D) := by
    filter_upwards [hb] with x hx
    obtain ⟨C, r, hC, hr, hr', h⟩ := hx
    exact ⟨C / (1 - r), div_nonneg hC (sub_nonneg.mpr hr'.le),
      h.mono fun _ hy => weight_bounds_of_geometric hr hr' hy⟩
  refine ⟨?_, ?_, hd⟩
  · filter_upwards [hb] with x hx
    obtain ⟨_, _, _, hr, hr', h⟩ := hx
    exact h.mono fun _ hy =>
      summable_logWeightSeries_of_bound hr hr' (Eventually.of_forall hy)
  · filter_upwards [hm, hd] with x hx hd'
    obtain ⟨D, _, h⟩ := hd'
    have hl := (weightedFamily_bounds (L := L) hJ h).1 univ
    have hu := (weightedFamily_bounds (L := L) hJ h).2 univ
    rw [smul_apply, smul_eq_mul] at hl hu
    refine ⟨?_, ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hx.2) hu⟩
    intro hz
    rw [hz] at hl
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr (Real.exp_pos (-D))).ne' hx.1
      (nonpos_iff_eq_zero.mp hl)

end Kernel

variable [PseudoMetricSpace X]

/-- Backward contraction wins against growth of the Hölder constant when
the growth exponent is below the contraction rate times the Hölder exponent.
The extra exponential in the prefactor accounts for the shift by one. -/
theorem logWeightSeries_le_of_holder {x y : X} {r C D α b : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hα : 0 < α)
    (hd : ∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] y) ≤ C * Real.exp (-r * n))
    (hJ : ∀ n : ℕ, ‖J (T.symm^[n] x) - J (T.symm^[n] y)‖ ≤
      D * Real.exp (b * n) * dist (T.symm^[n] x) (T.symm^[n] y) ^ α)
    (n : ℕ) :
    ‖logWeightSeries T J x y n‖ ≤ D * C ^ α * Real.exp (b - r * α) * Real.exp (b - r * α) ^ n := by
  have aux (m : ℕ) : ‖J (T.symm^[m] x) - J (T.symm^[m] y)‖ ≤
      D * C ^ α * Real.exp (b - r * α) ^ m := by
    refine (hJ m).trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg (hd m) hα.le)
      (mul_nonneg hD (Real.exp_pos _).le)).trans_eq ?_)
    rw [Real.mul_rpow hC (Real.exp_pos _).le, ← Real.exp_mul, ← Real.exp_nat_mul,
      show (m : ℝ) * (b - r * α) = b * m + -r * m * α by ring, Real.exp_add]
    ring
  have h := aux (n + 1)
  rw [pow_succ', ← mul_assoc] at h
  exact h

/-- Uniform orbit estimates on one atom give a common geometric majorant
for almost every point of its reference measure. -/
theorem geometric_logWeightSeries_of_holder {x : X} {ν : Measure X} {r C D α b : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hα : 0 < α) (hb : b < r * α)
    (hd : ∀ᵐ y ∂ν, ∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] y) ≤ C * Real.exp (-r * n))
    (hJ : ∀ᵐ y ∂ν, ∀ n : ℕ, ‖J (T.symm^[n] x) - J (T.symm^[n] y)‖ ≤
      D * Real.exp (b * n) * dist (T.symm^[n] x) (T.symm^[n] y) ^ α) :
    ∃ C' q : ℝ, 0 ≤ C' ∧ 0 ≤ q ∧ q < 1 ∧
      ∀ᵐ y ∂ν, ∀ n : ℕ, ‖logWeightSeries T J x y n‖ ≤ C' * q ^ n := by
  refine ⟨D * C ^ α * Real.exp (b - r * α), Real.exp (b - r * α),
    mul_nonneg (mul_nonneg hD (Real.rpow_nonneg hC _)) (Real.exp_pos _).le,
    (Real.exp_pos _).le, Real.exp_lt_one_iff.mpr (sub_neg.mpr hb), ?_⟩
  filter_upwards [hd, hJ] with y hy hy' using logWeightSeries_le_of_holder hC hD hα hy hy'

end LedrappierYoung
