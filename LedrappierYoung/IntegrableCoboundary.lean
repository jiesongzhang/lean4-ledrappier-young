import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-!
# An integrable coboundary with measurable transfer function

Truncating the transfer function to a bounded interval preserves
the coboundary identity for the truncated differences and bounds
their absolute values by the original integrable difference.
-/

open MeasureTheory Filter
open scoped Topology

namespace LedrappierYoung

/-- No integrability of the transfer function is required. -/
theorem integral_zero_of_measurable_coboundary {X : Type} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {T : X → X} {f g : X → ℝ}
    (ht : MeasurePreserving T μ μ) (hf : Integrable f μ) (hg : Measurable g)
    (he : ∀ᵐ x ∂μ, f x = g (T x) - g x) : (∫ x, f x ∂μ) = 0 := by
  let u (n : ℕ) (x : X) := max (min (g x) (n : ℝ)) (-(n : ℝ))
  let F (n : ℕ) (x : X) := u n (T x) - u n x
  have hm (n) : Measurable (u n) := (hg.min measurable_const).max measurable_const
  have hi (n) : Integrable (u n) μ := by
    refine Integrable.of_bound (hm n).aestronglyMeasurable n (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨le_max_right _ _, max_le (min_le_right _ _)
      ((neg_nonpos.mpr (Nat.cast_nonneg n)).trans (Nat.cast_nonneg n))⟩
  have hz (n) : (∫ x, F n x ∂μ) = 0 := by
    have hu : Integrable (u n) (μ.map T) := by rw [ht.map_eq]; exact hi n
    have hc : Integrable (fun x => u n (T x)) μ := hu.comp_measurable ht.measurable
    have hmap := integral_map ht.aemeasurable hu.aestronglyMeasurable
    rw [ht.map_eq] at hmap
    unfold F
    rw [integral_sub hc (hi n), ← hmap, sub_self]
  have hb (n) : ∀ᵐ x ∂μ, ‖F n x‖ ≤ ‖f x‖ := by
    filter_upwards [he] with x hx
    rw [hx, Real.norm_eq_abs, Real.norm_eq_abs]
    refine (abs_max_sub_max_le_abs (min (g (T x)) (n : ℝ))
      (min (g x) (n : ℝ)) (-(n : ℝ))).trans ?_
    simpa only [sub_self, abs_zero, max_eq_left (abs_nonneg (g (T x) - g x))] using
      abs_min_sub_min_le_max (g (T x)) (n : ℝ) (g x) (n : ℝ)
  have hu (x : X) : ∀ᶠ n in atTop, u n x = g x := by
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop |g x|)] with n hn
    obtain ⟨h₁, h₂⟩ := abs_le.mp hn
    unfold u
    rw [min_eq_left h₂, max_eq_left h₁]
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x)) := by
    filter_upwards [he] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [hu (T x), hu x] with n h₁ h₂
    exact hx.trans (congrArg₂ (· - ·) h₁ h₂).symm
  have h := tendsto_integral_of_dominated_convergence (F := F) (fun x => ‖f x‖)
    (fun n => (((hm n).comp ht.measurable).sub (hm n)).aestronglyMeasurable)
    hf.norm hb hlim
  rw [show (fun n => ∫ x, F n x ∂μ) = (fun _ : ℕ => 0) from funext hz] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

end LedrappierYoung
