import BothTimes
import LedrappierYoung.Slack
import Mathlib.MeasureTheory.Function.Floor

/-!
# A common shift for integer grids along an orbit

Taking fractional parts reduces all integer translates of a cut to one
boundary test per coordinate. A shift away from the endpoints of the unit
interval keeps the neighboring translates away from small perturbations.
-/

open MeasureTheory Filter Set SmoothDynamics.BoundaryClearance
open scoped ENNReal Topology

namespace LedrappierYoung.Recurrent

/-- A perturbation smaller than a quarter and the distance to the cut
in the current unit interval preserves the shifted integer part. -/
private theorem floor_stable {a y t : ℝ} (ht : t ∈ Ioo (1/4 : ℝ) (3/4))
    (hsmall : |y - a| < 1/4) (hcut : |y - a| < |Int.fract a - t|) :
    ⌊a - t⌋ = ⌊y - t⌋ := by
  have hlo := Int.floor_le a
  have hhi := Int.lt_floor_add_one a
  obtain ⟨ht₁, ht₂⟩ := ht
  obtain ⟨hy₁, hy₂⟩ := abs_lt.mp hsmall
  unfold Int.fract at hcut
  rcases lt_or_ge (a - (⌊a⌋ : ℝ)) t with h | h
  · rw [abs_of_neg (sub_neg.mpr h)] at hcut
    have hy := (abs_lt.mp hcut).2
    refine (show ⌊a - t⌋ = ⌊a⌋ - 1 from ?_).trans (Eq.symm ?_)
    all_goals
      rw [Int.floor_eq_iff, Int.cast_sub, Int.cast_one]
      constructor <;> linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hcut
    have hy := (abs_lt.mp hcut).1
    refine (show ⌊a - t⌋ = ⌊a⌋ from ?_).trans (Eq.symm ?_)
    all_goals
      rw [Int.floor_eq_iff]
      constructor <;> linarith

/-- One shift works simultaneously in every coordinate. At almost every
center a single positive constant controls all iterates, including the
initial finite segment of the orbit. -/
theorem grid_cut {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {F : X → X} (hi : MeasurePreserving F μ μ) {m : ℕ} {g : X → Fin m → ℝ}
    (hg : Measurable g) {r : ℝ} (hr : 0 < r) :
    ∃ t : ℝ, ∀ᵐ x ∂μ, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ j : Fin m, ∀ y : ℝ,
      |y - g (F^[n] x) j| < C * scale (-r) n → ⌊g (F^[n] x) j - t⌋ = ⌊y - t⌋ := by
  have hs : Summable (scale (-r)) := by
    unfold scale
    simpa only [Real.exp_nat_mul] using summable_geometric_of_lt_one
      (Real.exp_pos (-r)).le (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hr))
  have hgood : ∀ᵐ t : ℝ ∂volume, ∀ j : Fin m,
      (∑' n, μ {x | |Int.fract (g x j) - t| ≤ scale (-r) n}) ≠ ∞ :=
    ae_all_iff.mpr fun j => ae_summable_layers μ (hg.eval (a := j)).fract hs
  have hvol : volume (Ioo (1/4 : ℝ) (3/4)) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  obtain ⟨t, ht, ht'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hvol
    (ae_restrict_of_ae hgood)
  have hc : ∀ᵐ x ∂μ, ∀ j : Fin m, ∃ δ : ℝ, 0 < δ ∧
      ∀ n : ℕ, δ * scale (-r) n ≤ |Int.fract (g (F^[n] x) j) - t| :=
    ae_all_iff.mpr fun j => ae_clearance_of_summable
      (b := fun x => |Int.fract (g x j) - t|) hi (scale_pos (-r)) (ht' j)
  refine ⟨t, ?_⟩
  filter_upwards [hc] with x hx
  choose δ hδ hbound using hx
  have hnear : ∀ᶠ c : ℝ in 𝓝 0, c < 1/4 ∧ ∀ j, c < δ j :=
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/4)).and
      (eventually_all.mpr fun j => eventually_lt_nhds (hδ j))
  have hpos : ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c := eventually_mem_nhdsWithin
  obtain ⟨C, hC, hcap, hCδ⟩ := (hpos.and (hnear.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨C, hC, fun n j y hy => floor_stable ht ?_ ?_⟩
  · have hle : scale (-r) n ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos
        (Nat.cast_nonneg _) (neg_nonpos.mpr hr.le))
    exact (hy.trans_le (mul_le_of_le_one_right hC.le hle)).trans hcap
  · exact hy.trans_le ((mul_le_mul_of_nonneg_right (hCδ j).le (scale_pos _ _).le).trans
      (hbound j n))

end LedrappierYoung.Recurrent
