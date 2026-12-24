import LedrappierYoung.TransverseGrid
import LedrappierYoung.WindowBound

/-!
# Typical mass of exponentially small metric balls

A family of finite partitions with alphabet growth rate at most `a`
has cells of mass at least `exp (-n * b)` eventually at almost every
centre, for every `b > a`. Apply this to coordinates at a slightly
finer scale than the requested ball. No lower regularity of the
measure is assumed.
-/

open Set Filter MeasureTheory Metric
open scoped NNReal

namespace LedrappierYoung

variable {X : Type} [MeasurableSpace X]

theorem Block.Budget.ae_cell_mass {Q : ℕ → Block X} {a b : ℝ}
    (h : Block.Budget Q a) (μ : Measure X) [IsFiniteMeasure μ] (hab : a < b) :
    ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (Real.exp (-(n : ℝ) * b)) ≤ μ ((Q n).cell x) := by
  let t (n : ℕ) := Real.exp (-(n : ℝ) * b)
  let bad (n : ℕ) := {x | μ.real ((Q n).cell x) < t n}
  have hbad (n : ℕ) : μ.real (bad n) ≤ Fintype.card (Q n).I * t n := by
    let E (i : (Q n).I) := {x | (Q n).read x = i} ∩ bad n
    have he (i : (Q n).I) : μ.real (E i) ≤ t n := by
      rcases (E i).eq_empty_or_nonempty with h₀ | ⟨x, hx, hx'⟩
      · rw [h₀, measureReal_empty]
        exact (Real.exp_pos _).le
      · apply le_trans _ (le_of_lt (show μ.real ((Q n).cell x) < t n from hx'))
        exact measureReal_mono (fun y hy => (show (Q n).read y = i from hy.1).trans
          (show (Q n).read x = i from hx).symm)
    calc
      _ ≤ μ.real (⋃ i, E i) := measureReal_mono fun x hx =>
        mem_iUnion.mpr ⟨(Q n).read x, rfl, hx⟩
      _ ≤ ∑ i, μ.real (E i) := measureReal_iUnion_fintype_le E
      _ ≤ ∑ _i : (Q n).I, t n := Finset.sum_le_sum fun i _ => he i
      _ = _ := by simp
  obtain ⟨r, hr, hcard⟩ := h
  obtain ⟨c, h₁, h₂⟩ := exists_between hab
  have hsum : Summable (fun n => μ.real (bad n)) := by
    refine Summable.of_norm_bounded_eventually
      (Real.summable_exp_nat_mul_iff.mpr (sub_neg.mpr h₂)) ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hcard, rate_le_scale hr h₁] with n hn hn'
    rw [Real.norm_of_nonneg measureReal_nonneg]
    refine (hbad n).trans ((mul_le_mul_of_nonneg_right (hn.trans hn') (Real.exp_pos _).le).trans_eq ?_)
    unfold scale
    rw [← Real.exp_add]
    congr 1
    ring
  have hnull : (∑' n, μ (bad n)) ≠ ⊤ := by
    simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      using hsum.tsum_ofReal_ne_top
  filter_upwards [ae_eventually_notMem hnull] with x hx
  exact hx.mono fun n hn => (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr
    (le_of_not_gt hn)

variable [MetricSpace X] [CompactSpace X] [BorelSpace X]
    {m : ℕ} {π : X → Fin m → ℝ} {K J : ℝ≥0}

theorem typical_mass_of_lt (μ : Measure X) [IsFiniteMeasure μ]
    (hp : LipschitzWith K π) (hj : AntilipschitzWith J π) {D : ℝ} (hD : (m : ℝ) < D)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (Real.exp (-(n : ℝ) * (D * ε))) ≤
        μ (ball x (Real.exp (-(n : ℝ) * ε))) := by
  obtain ⟨R, hR, hπ⟩ := (isCompact_range hp.continuous).isBounded.exists_pos_norm_le
  let f (x : X) := R⁻¹ • π x
  have hm : Measurable f := hp.continuous.measurable.const_smul R⁻¹
  have hf (x : X) : ‖f x‖ ≤ 1 := by
    rw [show f x = R⁻¹ • π x from rfl, norm_smul, norm_inv, Real.norm_of_nonneg hR.le,
      inv_mul_le_iff₀ hR, mul_one]
    exact hπ _ (mem_range_self x)
  let η := (D - m) * ε / (m + 1)
  have hη : 0 < η := div_pos (mul_pos (sub_pos.mpr hD) hε) (by positivity)
  have hgap : (ε + η) * m < D * ε := by
    have h : η * (m + 1) = (D - m) * ε := div_mul_cancel₀ _ (by positivity)
    linarith only [h, hη]
  obtain ⟨Q, hQ, hdist⟩ := exists_transverse_grid hm hf (add_pos hε hη)
  have he := eventually_mul_scale_lt (show 0 < (J + 1 : ℝ) * R by positivity)
    (show -(ε + η) < -ε by linarith only [hη])
  filter_upwards [hQ.ae_cell_mass μ hgap] with x hx
  filter_upwards [hx, he] with n hn hn'
  refine hn.trans (measure_mono fun y hy => mem_ball.mpr ?_)
  have hd := hdist n y x hy
  unfold f at hd
  rw [dist_smul₀, norm_inv, Real.norm_of_nonneg hR.le, inv_mul_le_iff₀ hR] at hd
  simp only [scale, mul_neg, ← neg_mul] at hn'
  exact ((hj.le_mul_dist y x).trans (mul_le_mul (show (J : ℝ) ≤ J + 1 by simp) hd dist_nonneg (by positivity))).trans_lt
    (by rwa [mul_assoc] at hn')

theorem typical_mass (μ : Measure X) [IsProbabilityMeasure μ]
    (hp : LipschitzWith K π) (hj : AntilipschitzWith J π) :
    ∃ D : ℝ, 0 < D ∧ ∀ ε : ℝ, 0 < ε → ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (Real.exp (-(n : ℝ) * (D * ε))) ≤
        μ (ball x (Real.exp (-(n : ℝ) * ε))) :=
  ⟨m + 1, by positivity, fun _ hε => typical_mass_of_lt μ hp hj (by simp) hε⟩

end LedrappierYoung
