import LedrappierYoung.DeterminantRate
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# A measurable envelope for volume growth

Test a linear map by all determinants of `B ∘ A + C` with bounded
coefficients. The identity provides a baseline of one. On each basis
vector a test grows at most as fast as the positive part of the given
exponent. This gives a common upper bound for the logarithmic rate.
-/

open Filter
open scoped Topology

namespace LedrappierYoung

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "EndV(" d ")" => (V(d) →L[ℝ] V(d))
private abbrev VolumeTests (d : ℕ) := {p : EndV(d) × EndV(d) // ‖p.1‖ ≤ 2 ∧ ‖p.2‖ ≤ 2}

variable {d : ℕ}

/-- The largest determinant magnitude obtained by bounded linear tests. -/
noncomputable def volumeEnvelope (A : EndV(d)) : ℝ :=
  ⨆ p : (VolumeTests d), |LinearMap.det ((p.val.1.comp A) + p.val.2).toLinearMap|

theorem volumeEnvelope_le (A : EndV(d)) (b : ℝ)
    (h : ∀ B C : EndV(d), ‖B‖ ≤ 2 → ‖C‖ ≤ 2 →
      |LinearMap.det ((B.comp A) + C).toLinearMap| ≤ b) :
    volumeEnvelope A ≤ b := by
  let : Nonempty (VolumeTests d) := ⟨⟨(0, 0), by simp⟩⟩
  unfold volumeEnvelope
  exact ciSup_le fun p => h p.val.1 p.val.2 p.property.1 p.property.2

private theorem tests_bddAbove (A : EndV(d)) :
    BddAbove (Set.range fun p : (VolumeTests d) =>
      |LinearMap.det ((p.val.1.comp A) + p.val.2).toLinearMap|) := by
  obtain ⟨K, hK, hdet⟩ := abs_det_le d
  refine ⟨K * (2 * ‖A‖ + 2) ^ d, ?_⟩
  rintro _ ⟨p, rfl⟩
  refine (hdet (p.val.1.comp A + p.val.2)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) ?_ d) hK.le)
  exact (norm_add_le _ _).trans (add_le_add
    ((p.val.1.opNorm_comp_le A).trans
      (mul_le_mul_of_nonneg_right p.property.1 (norm_nonneg _))) p.property.2)

theorem le_volumeEnvelope (A B C : EndV(d)) (hB : ‖B‖ ≤ 2) (hC : ‖C‖ ≤ 2) :
    |LinearMap.det ((B.comp A) + C).toLinearMap| ≤ volumeEnvelope A := by
  exact le_ciSup (tests_bddAbove A) ⟨(B, C), hB, hC⟩

theorem one_le_volumeEnvelope (A : EndV(d)) : 1 ≤ volumeEnvelope A := by
  have hI : ‖ContinuousLinearMap.id ℝ V(d)‖ ≤ 1 :=
    ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := V(d))
  have h := le_volumeEnvelope A 0 (ContinuousLinearMap.id ℝ V(d))
    (by simp) (hI.trans one_le_two)
  have he : ((0 : EndV(d)).comp A + ContinuousLinearMap.id ℝ V(d)).toLinearMap =
      (LinearMap.id : V(d) →ₗ[ℝ] V(d)) := by
    apply LinearMap.ext
    intro x
    change (0 : V(d)) + x = x
    exact zero_add x
  rwa [he, LinearMap.det_id, abs_one] at h

private theorem continuous_test_det (B C : EndV(d)) :
    Continuous (fun A : EndV(d) => |LinearMap.det ((B.comp A) + C).toLinearMap|) := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  have hm : Continuous (fun v : Fin d → V(d) => b.toMatrix v) := by
    refine continuous_matrix fun i j => ?_
    exact (b.coord i).continuous_of_finiteDimensional.comp (continuous_apply j)
  have hd : Continuous b.det := hm.matrix_det
  have hv : Continuous (fun A : EndV(d) => ((B.comp A) + C).toLinearMap ∘ b) := by
    refine continuous_pi fun i => ?_
    change Continuous (fun A : EndV(d) => B (A (b i)) + C (b i))
    exact (B.continuous.comp (ContinuousLinearMap.apply ℝ V(d) (b i)).continuous).add
      continuous_const
  have ht : Continuous (fun A : EndV(d) => b.det (((B.comp A) + C).toLinearMap ∘ b)) :=
    hd.comp hv
  have hdet : Continuous (fun A : EndV(d) => LinearMap.det ((B.comp A) + C).toLinearMap) := by
    simpa only [b.det_comp, b.det_self, mul_one] using ht
  exact hdet.abs

/-- Even the uncountable supremum is lower semicontinuous. -/
theorem lowerSemicontinuous_volumeEnvelope : LowerSemicontinuous (volumeEnvelope (d := d)) :=
  lowerSemicontinuous_ciSup (f := fun (p : (VolumeTests d)) (A : EndV(d)) =>
    |LinearMap.det ((p.val.1.comp A) + p.val.2).toLinearMap|) tests_bddAbove
      fun p => (continuous_test_det p.val.1 p.val.2).lowerSemicontinuous

theorem measurable_volumeEnvelope : Measurable (volumeEnvelope (d := d)) := by
  exact lowerSemicontinuous_volumeEnvelope.measurable

variable {ι : Type} [Fintype ι]

/-- A single basis-dependent constant controls every choice of the two test maps. -/
theorem volumeEnvelope_le_columns (b : Module.Basis ι ℝ V(d)) :
    ∃ K : ℝ, 0 < K ∧ ∀ A : EndV(d),
      volumeEnvelope A ≤ K * ∏ i, max ‖A (b i)‖ 1 := by
  obtain ⟨M, hM, hdet⟩ := abs_det_le_prod b
  let k (i : ι) := 2 + 2 * ‖b i‖
  have hk (i : ι) : 0 < k i := by unfold k; positivity
  refine ⟨M * ∏ i, k i, mul_pos hM (Finset.prod_pos fun i _ => hk i), ?_⟩
  intro A
  refine volumeEnvelope_le _ _ fun B C hB hC => ?_
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  refine (hdet (B.comp A + C)).trans (mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_) hM.le)
  intro i _
  change ‖B (A (b i)) + C (b i)‖ ≤ k i * max ‖A (b i)‖ 1
  unfold k
  rw [add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (B.le_opNorm _).trans (mul_le_mul hB (le_max_left _ _) (norm_nonneg _) zero_le_two)
  · exact (C.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hC (norm_nonneg _)).trans
      (le_mul_of_one_le_right (mul_nonneg zero_le_two (norm_nonneg _)) (le_max_right _ _)))

/-- Upper exponential rate of the envelope from the individual column rates. -/
theorem volumeEnvelope_rate_upper (b : Module.Basis ι ℝ V(d)) (F : ℕ → EndV(d))
    (a : ι → ℝ) (hne : ∀ n i, F n (b i) ≠ 0)
    (hrate : ∀ i, Tendsto (fun n : ℕ => Real.log ‖F n (b i)‖ / (n : ℝ)) atTop (𝓝 (a i))) :
    ∀ c : ℝ, (∑ i, max (a i) 0) < c →
      ∀ᶠ n : ℕ in atTop, Real.log (volumeEnvelope (F n)) / (n : ℝ) < c := by
  obtain ⟨K, hK, hb⟩ := volumeEnvelope_le_columns b
  have hi (i : ι) : Tendsto (fun n : ℕ => Real.log (max ‖F n (b i)‖ 1) / (n : ℝ))
      atTop (𝓝 (max (a i) 0)) := by
    apply ((hrate i).max (tendsto_const_nhds (x := (0 : ℝ)))).congr'
    filter_upwards with n
    change max (Real.log ‖F n (b i)‖ / (n : ℝ)) 0 =
      Real.log (max ‖F n (b i)‖ 1) / (n : ℝ)
    have hp := norm_pos_iff.mpr (hne n i)
    rcases le_total ‖F n (b i)‖ 1 with h | h
    · rw [max_eq_right h, Real.log_one, zero_div,
        max_eq_right (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hp.le h)
          (Nat.cast_nonneg n))]
    · rw [max_eq_left h, max_eq_left (div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg n))]
  have hsum : Tendsto (fun n : ℕ => ∑ i, Real.log (max ‖F n (b i)‖ 1) / (n : ℝ))
      atTop (𝓝 (∑ i, max (a i) 0)) :=
    tendsto_finsetSum Finset.univ fun i _ => hi i
  have ht := ((tendsto_const_nhds (x := Real.log K)).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))).add hsum
  rw [zero_add] at ht
  intro c hc
  filter_upwards [ht.eventually_lt_const hc] with n hn
  refine lt_of_le_of_lt ?_ hn
  have hp (i : ι) : 0 < max ‖F n (b i)‖ 1 := zero_lt_one.trans_le (le_max_right _ _)
  have hprod : 0 < ∏ i, max ‖F n (b i)‖ 1 := Finset.prod_pos fun i _ => hp i
  have hp' : ∀ i ∈ Finset.univ, max ‖F n (b i)‖ 1 ≠ 0 := fun i _ => (hp i).ne'
  have he := Real.log_le_log (zero_lt_one.trans_le (one_le_volumeEnvelope (F n))) (hb (F n))
  rw [Real.log_mul hK.ne' hprod.ne', Real.log_prod hp'] at he
  simpa only [add_div, Finset.sum_div] using div_le_div_of_nonneg_right he (Nat.cast_nonneg n)

end LedrappierYoung
