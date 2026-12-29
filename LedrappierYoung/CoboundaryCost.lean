import LedrappierYoung.IntegrableCoboundary
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-!
# Integrability of a normalized reference cost

The logarithm of a reference probability is nonpositive. Thus the
coboundary coming from a change of normalizing factor is bounded above
by the Jacobian observable. Truncate the transfer function, apply Fatou
to the nonnegative difference from an integrable upper bound, then
integrate the original coboundary.
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LedrappierYoung

private theorem truncate_sub_le {a b r : ℝ} (h : a - b ≤ r) (hr : 0 ≤ r) (t : ℝ) :
    max (min a t) (-t) - max (min b t) (-t) ≤ r := by
  rw [sub_le_iff_le_add]
  refine max_le ?_ ((le_max_right _ _).trans (le_add_of_nonneg_left hr))
  have hm : min a t ≤ r + min b t := by
    rcases le_total b t with hb | hb
    · rw [min_eq_left hb]
      exact (min_le_left _ _).trans (sub_le_iff_le_add.mp h)
    · rw [min_eq_right hb]
      exact (min_le_right _ _).trans (le_add_of_nonneg_left hr)
  exact hm.trans (add_le_add le_rfl (le_max_left _ _))

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {T : X → X} {J g : X → ℝ}

/-- A one-sided integrable bound suffices to integrate a coboundary
with a merely measurable transfer function. -/
theorem integrable_coboundary_of_le (ht : MeasurePreserving T μ μ)
    (hJ : Integrable J μ) (hg : Measurable g)
    (he : ∀ᵐ x ∂μ, g (T x) - g x ≤ J x) :
    Integrable (fun x => g (T x) - g x) μ := by
  let u (n : ℕ) (x : X) := max (min (g x) (n : ℝ)) (-(n : ℝ))
  let D (n : ℕ) (x : X) := u n (T x) - u n x
  let F (n : ℕ) (x : X) := ‖J x‖ - D n x
  let f (x : X) := ‖J x‖ - (g (T x) - g x)
  have hm (n) : Measurable (u n) := (hg.min measurable_const).max measurable_const
  have hi (n) : Integrable (u n) μ := by
    refine Integrable.of_bound (hm n).aestronglyMeasurable n (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨le_max_right _ _, max_le (min_le_right _ _)
      ((neg_nonpos.mpr (Nat.cast_nonneg n)).trans (Nat.cast_nonneg n))⟩
  have hd (n) : Integrable (D n) μ := by
    have h : Integrable (u n) (μ.map T) := by rw [ht.map_eq]; exact hi n
    exact (h.comp_measurable ht.measurable).sub' (hi n)
  have hF (n) : Integrable (F n) μ := hJ.norm.sub' (hd n)
  have hmass (n) : (∫⁻ x, ‖F n x‖ₑ ∂μ) = ENNReal.ofReal (∫ x, ‖J x‖ ∂μ) := by
    have hn : (fun x => ‖F n x‖) =ᵐ[μ] F n := by
      filter_upwards [he] with x hx
      have hj : J x ≤ ‖J x‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
      have h : 0 ≤ F n x :=
        sub_nonneg.mpr (truncate_sub_le (hx.trans hj) (norm_nonneg _) n)
      rw [Real.norm_eq_abs, abs_of_nonneg h]
    have hz := integral_zero_of_measurable_coboundary ht (hd n) (hm n)
      (ae_of_all _ fun _ => rfl)
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hF n), integral_congr_ae hn]
    unfold F
    rw [integral_sub hJ.norm (hd n), hz, sub_zero]
  have hu (x : X) : ∀ᶠ n in atTop, u n x = g x := by
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop |g x|)] with n hn
    obtain ⟨hl, hr⟩ := abs_le.mp hn
    unfold u
    rw [min_eq_left hr, max_eq_left hl]
  have hlim (x : X) : Tendsto (fun n => F n x) atTop (𝓝 (f x)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hu (T x), hu x] with n h₁ h₂
    change f x = ‖J x‖ - (u n (T x) - u n x)
    unfold f
    rw [h₁, h₂]
  have hf : Integrable f μ := by
    refine ⟨aestronglyMeasurable_of_tendsto_ae _ (fun n => (hF n).aestronglyMeasurable)
      (ae_of_all _ hlim), ?_⟩
    have hfatou := lintegral_liminf_le' (u := atTop) (f := fun n x => ‖F n x‖ₑ)
      (μ := μ) (fun n => (hF n).aestronglyMeasurable.aemeasurable.eNorm)
    have ht' : Tendsto (fun n => ∫⁻ x, ‖F n x‖ₑ ∂μ) atTop
        (𝓝 (ENNReal.ofReal (∫ x, ‖J x‖ ∂μ))) := by
      apply tendsto_const_nhds.congr'
      exact Eventually.of_forall fun n => (hmass n).symm
    rw [ht'.liminf_eq] at hfatou
    have heq : (fun x => liminf (fun n => ‖F n x‖ₑ) atTop) = (fun x => ‖f x‖ₑ) :=
      funext fun x => (hlim x).eNorm.liminf_eq
    rw [heq] at hfatou
    exact hfatou.trans_lt ENNReal.ofReal_ne_top.lt_top
  refine (hJ.norm.sub' hf).congr (ae_of_all _ fun x => ?_)
  exact sub_sub_cancel _ _

/-- If the reference mass transforms by a Jacobian and a ratio of
measurable normalizers, its mean log-cost is the mean Jacobian
observable. No integrability of the log normalizer is assumed. -/
theorem log_cost_of_measurable_normalizer {q : X → ℝ} (ht : MeasurePreserving T μ μ)
    (hJ : Integrable J μ) (hg : Measurable g)
    (hq : ∀ᵐ x ∂μ, 0 ≤ q x ∧ q x ≤ 1)
    (he : ∀ᵐ x ∂μ, Real.log (q x) = -J x + g (T x) - g x) :
    Integrable (fun x => Real.log (q x)) μ ∧
      (∫ x, Real.log (q x) ∂μ) = -(∫ x, J x ∂μ) := by
  have hc : Integrable (fun x => g (T x) - g x) μ := by
    apply integrable_coboundary_of_le ht hJ hg
    filter_upwards [hq, he] with x hx h
    have hn := Real.log_nonpos hx.1 hx.2
    linarith only [hn, h]
  have hz := integral_zero_of_measurable_coboundary ht hc hg (ae_of_all _ fun _ => rfl)
  have hh : (fun x => Real.log (q x)) =ᵐ[μ] fun x => -J x + (g (T x) - g x) := by
    filter_upwards [he] with x hx
    rw [hx, add_sub_assoc]
  refine ⟨(hJ.neg.add hc).congr hh.symm, ?_⟩
  have hj : Integrable (fun x => -J x) μ := hJ.neg
  rw [integral_congr_ae hh, integral_add hj hc, integral_neg, hz, add_zero]

end LedrappierYoung
