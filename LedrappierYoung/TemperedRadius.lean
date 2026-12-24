import LedrappierYoung.PastCover
import LedrappierYoung.Slack
import SmoothDynamics.PesinBlocks
import ErgodicTheory.Ergodic.Birkhoff

/-!
# Tempered radii from integrable logarithmic increments

Birkhoff's theorem gives a limit for the average change of the log cost.
Recurrence forces this limit to vanish, even if the cost itself has no
integrable logarithm. A two-sided envelope then controls the Hölder error
on a measurable invariant conull set. Extending the radius by one on its
complement keeps the comparison of radii valid everywhere.
-/

open Filter MeasureTheory Set SmoothDynamics.PesinBlocks
open scoped Topology

namespace LedrappierYoung

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- An integrable increment suffices for sublinear growth of a measurable
function along almost every forward orbit. -/
theorem sublinear_of_integrable_increment {F : X → X} (ht : MeasurePreserving F μ μ)
    {c : X → ℝ} (hc : Measurable c) (hj : Integrable (fun x => c (F x) - c x) μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * c (F^[n] x)) atTop (𝓝 0) := by
  have hrec (j : ℕ) := ht.conservative.ae_mem_imp_frequently_image_mem
    (measurableSet_le (continuous_abs.measurable.comp hc)
      (measurable_const (a := (j : ℝ)))).nullMeasurableSet
  have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  change Integrable (c ∘ F - c) μ at hj
  filter_upwards [ErgodicTheory.tendsto_birkhoffAverage_ae ht hj, ae_all_iff.mpr hrec]
    with x hav hx
  obtain ⟨j, hj'⟩ := exists_nat_gt |c x|
  have hret : ∃ᶠ n : ℕ in atTop, |c (F^[n] x)| ≤ j := hx j hj'.le
  obtain ⟨L, hL⟩ : ∃ L : ℝ, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * c (F^[n] x)) atTop (𝓝 L) := by
    refine ⟨_, (hav.add (hi.mul_const (c x))).congr' (.of_forall fun n => ?_)⟩
    rw [birkhoffAverage, birkhoffSum_sub_apply, birkhoffSum_comp_apply,
      birkhoffSum_apply_sub_birkhoffSum, smul_eq_mul, mul_sub, sub_add_cancel]
  suffices L = 0 by rwa [this] at hL
  by_contra h
  have hzero : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * j) atTop (𝓝 0) := by
    simpa only [zero_mul] using hi.mul_const (j : ℝ)
  obtain ⟨n, hn, hlt⟩ := (hret.and_eventually
    (hzero.eventually_lt hL.abs (abs_pos.mpr h))).exists
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))] at hlt
  exact hlt.not_ge (mul_le_mul_of_nonneg_left hn (by positivity))

variable {T : X ≃ X} {K : X → ℝ} {α ε η D : ℝ}

omit [MeasurableSpace X] in
/-- Turn a one-step logarithmic bound into a lower bound at every past time. -/
theorem radius_past {ρ : X → ℝ} (hρ : ∀ x, 0 < ρ x)
    (hs : ∀ x, |Real.log (ρ (T x)) - Real.log (ρ x)| ≤ η) (x : X) (n : ℕ) :
    ρ x * scale (-η) n ≤ ρ (T.symm^[n] x) := by
  apply (Real.log_le_log_iff (mul_pos (hρ _) (scale_pos _ _)) (hρ _)).mp
  rw [Real.log_mul (hρ _).ne' (scale_pos _ _).ne', scale, Real.log_exp]
  induction n with
  | zero => simp
  | succ n ih =>
    have h := (abs_le.mp (hs (T.symm (T.symm^[n] x)))).2
    rw [Function.iterate_succ_apply', Nat.cast_succ]
    rw [T.apply_symm_apply] at h
    linarith

/-- A Hölder bound on a slowly varying radius follows from integrability of
the one-step change of the log cost. Neither ergodicity nor integrability
of the log cost itself is needed. -/
theorem tempered_radius_of_integrable_increment
    (ht : MeasurePreserving T μ μ) (hi : MeasurePreserving T.symm μ μ)
    (hK : Measurable K) (hk : ∀ᵐ x ∂μ, 1 ≤ K x)
    (hj : Integrable (fun x => Real.log (K (T x)) - Real.log (K x)) μ)
    (hα : 0 < α) (hε : 0 < ε) (hη : 0 < η) :
    ∃ (ρ : X → ℝ) (E : Set X), Measurable ρ ∧ (∀ x, 0 < ρ x) ∧ (∀ x, ρ x ≤ 1) ∧
      MeasurableSet E ∧ (∀ᵐ x ∂μ, x ∈ E) ∧ (∀ x, T x ∈ E ↔ x ∈ E) ∧
      (∀ x ∈ E, K x * ρ x ^ α ≤ ε) ∧
      (∀ x, |Real.log (ρ (T x)) - Real.log (ρ x)| ≤ η) ∧
      ∀ x (n : ℕ), ρ x * scale (-η) n ≤ ρ (T.symm^[n] x) := by
  classical
  let S : X ≃ᵐ X := ⟨T, ht.measurable, hi.measurable⟩
  let δ := min 1 ε
  have hd : 0 < δ := lt_min zero_lt_one hε
  let c := fun x => (Real.log (K x) - Real.log δ) / α
  have hc : Measurable c := (hK.log.sub measurable_const).div_const _
  have hcj : Integrable (fun x => c (T x) - c x) μ := by
    simpa only [c, div_sub_div_same, sub_sub_sub_cancel_right] using hj.div_const α
  have hci : Integrable (fun x => c (T.symm x) - c x) μ := by
    refine (hi.integrable_comp_of_integrable hcj).neg.congr (ae_of_all _ fun x => ?_)
    simp only [Pi.neg_apply, Function.comp_apply, T.apply_symm_apply, neg_sub]
  have hr : ∀ᵐ x ∂μ, Regular S c η x := by
    filter_upwards [sublinear_of_integrable_increment ht hc hcj,
      sublinear_of_integrable_increment hi hc hci] with x hf hb
    exact regular_of_sublinear hη hf hb
  obtain ⟨E, hE, he, hsub, hinv⟩ := invariant_core ht hi
    ((measurableSet_regular S hc η).inter (measurableSet_le measurable_const hK)) (hr.and hk)
  have hreg (x) (hx : x ∈ E) : Regular S c η x := (hsub hx).1
  have hcost (x) (hx : x ∈ E) : 1 ≤ K x := (hsub hx).2
  let ρ := E.piecewise (radius S c η) (fun _ => 1)
  have hon {x} (hx : x ∈ E) : ρ x = radius S c η x := piecewise_eq_of_mem _ _ _ hx
  have hoff {x} (hx : x ∉ E) : ρ x = 1 := piecewise_eq_of_notMem _ _ _ hx
  have hp (x) : 0 < ρ x := by
    by_cases hx : x ∈ E
    · rw [hon hx]
      exact radius_pos _ _ _ _
    · rw [hoff hx]
      exact zero_lt_one
  have hs (x) : |Real.log (ρ (T x)) - Real.log (ρ x)| ≤ η := by
    by_cases hx : x ∈ E
    · rw [hon ((hinv x).mpr hx), hon hx, radius, radius, Real.log_exp, Real.log_exp,
        neg_sub_neg, abs_sub_comm]
      have h1 : orbit S 1 x = T x := by rw [orbit, zpow_one]
      simpa only [h1, Int.cast_one, abs_one, mul_one] using (hreg x hx).slow hη.le 1
    · rw [hoff (mt (hinv x).mp hx), hoff hx, sub_self, abs_zero]
      exact hη.le
  refine ⟨ρ, E, Measurable.piecewise hE (measurable_radius S hc η) measurable_const, hp,
    ?_, hE, he, hinv, ?_, hs, radius_past hp hs⟩
  · intro x
    by_cases hx : x ∈ E
    · rw [hon hx]
      refine (hreg x hx).radius_le.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ?_))
      exact div_nonneg (sub_nonneg.mpr ((Real.log_nonpos hd.le (min_le_left _ _)).trans
        (Real.log_nonneg (hcost x hx)))) hα.le
    · exact (hoff hx).le
  · intro x hx
    have hx' := zero_lt_one.trans_le (hcost x hx)
    refine le_trans ?_ (show δ ≤ ε from min_le_right _ _)
    apply (Real.log_le_log_iff (mul_pos hx' (Real.rpow_pos_of_pos (hp x) α)) hd).mp
    rw [Real.log_mul hx'.ne' (Real.rpow_pos_of_pos (hp x) α).ne', Real.log_rpow (hp x),
      hon hx, radius, Real.log_exp]
    have h := (div_le_iff₀ hα).mp (show (Real.log (K x) - Real.log δ) / α ≤
      envelope S c η x from (hreg x hx).le_envelope)
    linarith

/-- Bounded logarithmic jumps give radii with arbitrary prescribed
tempering and Hölder error tolerances. -/
theorem tempered_radius (ht : MeasurePreserving T μ μ) (hi : MeasurePreserving T.symm μ μ)
    (hK : Measurable K) (hk : ∀ᵐ x ∂μ, 1 ≤ K x)
    (hj : ∀ᵐ x ∂μ, |Real.log (K (T x)) - Real.log (K x)| ≤ D)
    (hα : 0 < α) (hε : 0 < ε) (hη : 0 < η) :
    ∃ (ρ : X → ℝ) (E : Set X), Measurable ρ ∧ (∀ x, 0 < ρ x) ∧ (∀ x, ρ x ≤ 1) ∧
      MeasurableSet E ∧ (∀ᵐ x ∂μ, x ∈ E) ∧ (∀ x, T x ∈ E ↔ x ∈ E) ∧
      (∀ x ∈ E, K x * ρ x ^ α ≤ ε) ∧
      (∀ x, |Real.log (ρ (T x)) - Real.log (ρ x)| ≤ η) ∧
      ∀ x (n : ℕ), ρ x * scale (-η) n ≤ ρ (T.symm^[n] x) := by
  apply tempered_radius_of_integrable_increment ht hi hK hk _ hα hε hη
  exact (integrable_const D).mono'
    (((hK.log.comp ht.measurable).sub hK.log).aestronglyMeasurable)
    (by simpa only [Real.norm_eq_abs] using hj)

end LedrappierYoung
