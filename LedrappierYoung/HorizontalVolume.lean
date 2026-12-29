import LedrappierYoung.PlaqueVolume
import LedrappierYoung.ExpVolume
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Horizontal volume comparison

Compare two parametrized images using the Lipschitz constant of the
map that recovers the first image from the second. After applying the
inverse linear part, the loss is controlled by the relative error of
the horizontal differences.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

namespace LedrappierYoung

local notation "S(" m ")" => EuclideanSpace ℝ (Fin m)

variable {m : ℕ} {ι : Type}

/-- A Lipschitz comparison on pairs of parameters gives a measure
bound on the images, even if the parametrizations have repetitions. -/
theorem range_volume_le {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {u : ι → S(m)} {y : ι → X} {C : ℝ} (hC : 0 < C)
    (h : ∀ s t, dist (u s) (u t) ≤ C * dist (y s) (y t)) :
    evol (-(m : ℝ) * Real.log C) * μH[(m : ℝ)] (range u) ≤ μH[(m : ℝ)] (range y) := by
  classical
  let g (z : X) := if hz : z ∈ range y then u (Classical.choose hz) else 0
  have hg (s : ι) : g (y s) = u s := by
    have hs : y s ∈ range y := ⟨s, rfl⟩
    have he : y (Classical.choose hs) = y s := Classical.choose_spec hs
    unfold g
    rw [dite_eq_left hs]
    have hd := h (Classical.choose hs) s
    rw [he, dist_self, mul_zero] at hd
    exact dist_le_zero.mp hd
  have hL : LipschitzOnWith ⟨C, hC.le⟩ g (range y) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
    rw [hg, hg]
    exact h s t
  have hR : g '' range y = range u := by
    ext z
    constructor
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
      exact ⟨s, (hg s).symm⟩
    · rintro ⟨s, rfl⟩
      exact ⟨y s, ⟨s, rfl⟩, hg s⟩
  have hbound := hL.hausdorffMeasure_image_le (Nat.cast_nonneg m)
  rw [hR, ENNReal.rpow_natCast] at hbound
  rw [neg_mul]
  apply evol_mul_le_of_le
  rw [evol, Real.exp_nat_mul, Real.exp_log hC, ENNReal.ofReal_pow hC.le,
    ENNReal.ofReal_eq_coe_nnreal hC.le]
  exact hbound

private theorem linear_image_volume (A : S(m) ≃L[ℝ] S(m)) (s : Set S(m)) :
    μH[(m : ℝ)] (A '' s) =
      evol (Real.log |LinearMap.det A.toContinuousLinearMap.toLinearMap|) * μH[(m : ℝ)] s := by
  have hdet : LinearMap.det A.toContinuousLinearMap.toLinearMap ≠ 0 :=
    A.toLinearEquiv.isUnit_det'.ne_zero
  have h := Measure.addHaar_image_continuousLinearEquiv
    (μH[Module.finrank ℝ S(m)] : Measure S(m)) A s
  rw [finrank_euclideanSpace_fin] at h
  rw [evol, Real.exp_log (abs_pos.mpr hdet)]
  exact h

/-- Comparing differences after applying the inverse linear part
gives a determinant lower bound with an explicit distortion loss. -/
theorem horizontal_volume {u v : ι → S(m)} {A : S(m) ≃L[ℝ] S(m)} {e : ℝ}
    (he : 0 ≤ e) (he' : e ≤ 1 / 2)
    (h : ∀ s t, ‖A.symm (v s - v t) - (u s - u t)‖ ≤ e * dist (u s) (u t)) :
    evol (Real.log |LinearMap.det A.toContinuousLinearMap.toLinearMap| - 2 * (m : ℝ) * e) *
      μH[(m : ℝ)] (range u) ≤ μH[(m : ℝ)] (range v) := by
  let w (s : ι) := A.symm (v s)
  have hC : 1 ≤ Real.exp (2 * e) * (1 - e) := by
    calc
      1 ≤ (2 * e + 1) * (1 - e) := by
        nlinarith only [mul_nonneg he (sub_nonneg.mpr he')]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (by linarith only [he'])
  have hd (s t : ι) : dist (u s) (u t) ≤ Real.exp (2 * e) * dist (w s) (w t) := by
    have hr : dist (u s) (u t) - dist (w s) (w t) ≤ e * dist (u s) (u t) := by
      calc
        _ = ‖u s - u t‖ - ‖w s - w t‖ := by rw [dist_eq_norm, dist_eq_norm]
        _ ≤ |‖u s - u t‖ - ‖w s - w t‖| := le_abs_self _
        _ = |‖w s - w t‖ - ‖u s - u t‖| := abs_sub_comm _ _
        _ ≤ ‖(w s - w t) - (u s - u t)‖ := abs_norm_sub_norm_le _ _
        _ ≤ _ := by simpa only [w, map_sub] using h s t
    have hlow : (1 - e) * dist (u s) (u t) ≤ dist (w s) (w t) := by
      rw [sub_mul, one_mul]
      linarith only [hr]
    calc
      _ = 1 * dist (u s) (u t) := (one_mul _).symm
      _ ≤ Real.exp (2 * e) * (1 - e) * dist (u s) (u t) :=
        mul_le_mul_of_nonneg_right hC dist_nonneg
      _ = Real.exp (2 * e) * ((1 - e) * dist (u s) (u t)) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow (Real.exp_pos _).le
  have hw := range_volume_le (Real.exp_pos (2 * e)) hd
  rw [Real.log_exp] at hw
  have hR : A '' range w = range v := by
    ext z
    constructor
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
      exact ⟨s, (A.apply_symm_apply (v s)).symm⟩
    · rintro ⟨s, rfl⟩
      exact ⟨w s, ⟨s, rfl⟩, A.apply_symm_apply (v s)⟩
  have hA := linear_image_volume A (range w)
  rw [hR] at hA
  have herr (a : ℝ) : a - 2 * (m : ℝ) * e = a + -(m : ℝ) * (2 * e) := by ring
  rw [herr, ← evol_mul, mul_assoc, hA]
  exact mul_le_mul_of_nonneg_left hw bot_le

end LedrappierYoung
