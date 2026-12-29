import LedrappierYoung.BlockGrowth
import Mathlib.Dynamics.BirkhoffSum.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Ring

/-!
# Logarithmic volume change in adapted frames

The frame contributions telescope along the past. The last frame can
only increase the volume when its inverse is nonexpanding.
-/

open MeasureTheory Metric

namespace LedrappierYoung

variable {X S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

/-- Logarithm of the volume factor of a linear isomorphism. -/
noncomputable def blockLog (A : S ≃L[ℝ] S) : ℝ :=
  Real.log |LinearMap.det A.toContinuousLinearMap.toLinearMap|

theorem blockLog_symm (A : S ≃L[ℝ] S) : blockLog A.symm = -blockLog A := by
  have he : LinearMap.det A.symm.toContinuousLinearMap.toLinearMap =
      (LinearMap.det A.toContinuousLinearMap.toLinearMap)⁻¹ :=
    A.toLinearEquiv.det_coe_symm
  unfold blockLog
  rw [he, abs_inv, Real.log_inv]

theorem blockLog_trans (A B : S ≃L[ℝ] S) :
    blockLog (A.trans B) = blockLog A + blockLog B := by
  have ha : LinearMap.det A.toContinuousLinearMap.toLinearMap ≠ 0 :=
    A.toLinearEquiv.isUnit_det'.ne_zero
  have hb : LinearMap.det B.toContinuousLinearMap.toLinearMap ≠ 0 :=
    B.toLinearEquiv.isUnit_det'.ne_zero
  have he : (A.trans B).toContinuousLinearMap.toLinearMap =
      B.toContinuousLinearMap.toLinearMap.comp A.toContinuousLinearMap.toLinearMap := rfl
  unfold blockLog
  rw [he, LinearMap.det_comp, abs_mul, Real.log_mul (abs_pos.mpr hb).ne' (abs_pos.mpr ha).ne',
    add_comm]

/-- A change of frames adds the difference of the frame logarithms. -/
theorem blockLog_adaptedStep (T : X ≃ X) (A P : X → S ≃L[ℝ] S) (x : X) :
    blockLog (adaptedStep T A P x) =
      blockLog (A x) + blockLog (P (T.symm x)) - blockLog (P x) := by
  rw [adaptedStep, blockLog_trans, blockLog_symm, blockLog_trans, sub_eq_add_neg, add_comm]

/-- If the inverse is nonexpanding, the image of the unit ball contains
the unit ball. Haar measure then forces the volume factor to be at least one. -/
theorem blockLog_nonneg {P : S ≃L[ℝ] S} (hp : ‖P.symm.toContinuousLinearMap‖ ≤ 1) :
    0 ≤ blockLog P := by
  letI : MeasurableSpace S := borel S
  letI : BorelSpace S := ⟨rfl⟩
  let μ : Measure S := Measure.addHaar
  let B := ball (0 : S) 1
  have hB : B ⊆ P '' B := by
    intro x hx
    refine ⟨P.symm x, ?_, P.apply_symm_apply x⟩
    simp only [B, mem_ball, dist_zero_right] at hx ⊢
    exact (P.symm.toContinuousLinearMap.le_opNorm x).trans_lt
      ((mul_le_of_le_one_left (norm_nonneg _) hp).trans_lt hx)
  have hm : μ B ≤ μ (P '' B) := measure_mono hB
  rw [Measure.addHaar_image_continuousLinearEquiv] at hm
  have hfin : μ B ≠ ⊤ := measure_ball_ne_top
  have hpos : 0 < (μ B).toReal :=
    ENNReal.toReal_pos (measure_ball_pos μ 0 zero_lt_one).ne' hfin
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hm
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)] at h
  unfold blockLog
  apply Real.log_nonneg
  exact le_of_not_gt fun hlt => (mul_lt_of_lt_one_left hpos hlt).not_ge h

/-- Sum the adapted logarithms along the past, expressing the original
logarithms as a forward Birkhoff sum from the earliest predecessor. -/
theorem sum_blockLog_adaptedStep [MeasurableSpace X] (T : X ≃ᵐ X)
    (A P : X → S ≃L[ℝ] S) {L : X → ℝ}
    (hA : ∀ x, blockLog (A x) = -L (T.symm x)) (x : X) (n : ℕ) :
    (∑ j ∈ Finset.range n, blockLog (adaptedStep T.toEquiv A P (T.symm^[j] x))) =
      -birkhoffSum T L n (T.symm^[n] x) + blockLog (P (T.symm^[n] x)) - blockLog (P x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs (z : X) : T.toEquiv.symm z = T.symm z := rfl
    rw [Finset.sum_range_succ, ih, blockLog_adaptedStep, hA, hs, birkhoffSum_succ_apply',
      Function.iterate_succ_apply', T.apply_symm_apply]
    ring

end LedrappierYoung
