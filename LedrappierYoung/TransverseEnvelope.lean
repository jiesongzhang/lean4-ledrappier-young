import LedrappierYoung.CodeBound
import ErgodicTheory.Ergodic.Birkhoff

/-!
# Uniform upper bounds for transverse growth

An integrable endpoint correction has sublinear growth along typical orbits.
For any slope strictly above the mean, the corrected Birkhoff sums thus admit
an affine upper bound valid at every time on a set of arbitrarily large measure.
-/

open Filter MeasureTheory ErgodicTheory Set

namespace LedrappierYoung

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Make an almost sure bound uniform by discarding a small measurable set.
The exceptional sets need only be measurable in the completion. -/
private theorem uniform_upper_of_ae_bddAbove {f : ℕ → X → ℝ}
    (hf : ∀ j, AEMeasurable (f j) μ)
    (h : ∀ᵐ x ∂μ, BddAbove (range fun j => f j x)) {b : ℝ} (hb : 0 < b) :
    ∃ U : Set X, MeasurableSet U ∧ μ.real Uᶜ < b ∧ ∃ C : ℝ, ∀ x ∈ U, ∀ j, f j x ≤ C := by
  let E (n : ℕ) := ⋃ j, {x | (n : ℝ) < f j x}
  have hm (n : ℕ) : NullMeasurableSet (E n) μ :=
    NullMeasurableSet.iUnion fun j => nullMeasurableSet_lt aemeasurable_const (hf j)
  have ha : Antitone E := by
    intro m n hmn
    exact iUnion_mono fun j _ hx => (show (m : ℝ) ≤ n by exact_mod_cast hmn).trans_lt hx
  have hz : μ (⋂ n, E n) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [h] with x hx hmem
    obtain ⟨C, hC⟩ := hx
    obtain ⟨n, hn⟩ := exists_nat_gt C
    obtain ⟨j, hj⟩ := mem_iUnion.mp (mem_iInter.mp hmem n)
    exact (hC (mem_range_self j)).not_gt (hn.trans hj)
  have ht := tendsto_measure_iInter_atTop hm ha ⟨0, measure_ne_top _ _⟩
  rw [hz] at ht
  have hr := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  rw [ENNReal.toReal_zero] at hr
  obtain ⟨n, hn⟩ := (hr.eventually_lt_const hb).exists
  refine ⟨(toMeasurable μ (E n))ᶜ, (measurableSet_toMeasurable _ _).compl, ?_, n, ?_⟩
  · rw [compl_compl, measureReal_def, measure_toMeasurable]
    exact hn
  · intro x hx j
    exact le_of_not_gt fun hgt => hx (subset_toMeasurable μ (E n) (mem_iUnion.mpr ⟨j, hgt⟩))

/-- The Birkhoff sum plus an integrable terminal cost has a uniform affine
upper bound on a measurable set with arbitrarily small complement. -/
theorem transverse_envelope {T : X → X} {φ ψ : X → ℝ}
    (ht : Ergodic T μ) (hf : Integrable φ μ) (hg : Integrable ψ μ)
    {r : ℝ} (hr : (∫ x, φ x ∂μ) < r) {b : ℝ} (hb : 0 < b) :
    ∃ U : Set X, MeasurableSet U ∧ μ.real Uᶜ < b ∧
      ∃ C : ℝ, ∀ x ∈ U, ∀ j : ℕ, birkhoffSum T φ j x + |ψ (T^[j] x)| ≤ C + j * r := by
  let f (j : ℕ) (x : X) := birkhoffSum T φ j x + |ψ (T^[j] x)| - j * r
  have hm (j : ℕ) : AEMeasurable (f j) μ := by
    have h₁ := integrable_birkhoffSum (n := j) ht.toMeasurePreserving hf
    have h₂ := (ht.toMeasurePreserving.iterate j).integrable_comp_of_integrable hg.abs
    exact (h₁.add h₂).aemeasurable.sub aemeasurable_const
  have h : ∀ᵐ x ∂μ, BddAbove (range fun j => f j x) := by
    filter_upwards [tendsto_birkhoffAverage_ae_integral ht hf,
      ae_tendsto_orbit_div_atTop_zero ht.toMeasurePreserving hg.abs] with x hx hy
    have hlim := hx.add hy
    rw [add_zero] at hlim
    apply IsBoundedUnder.bddAbove_range
    refine ⟨0, eventually_map.mpr ?_⟩
    filter_upwards [hlim.eventually_lt_const hr, eventually_gt_atTop 0] with j hj hj'
    change (j : ℝ)⁻¹ * birkhoffSum T φ j x + (j : ℝ)⁻¹ * |ψ (T^[j] x)| < r at hj
    rw [← mul_add, inv_mul_lt_iff₀ (Nat.cast_pos.mpr hj')] at hj
    exact sub_nonpos.mpr hj.le
  obtain ⟨U, hU, hU', C, hC⟩ := uniform_upper_of_ae_bddAbove hm h hb
  exact ⟨U, hU, hU', C, fun x hx j => sub_le_iff_le_add.mp (hC x hx j)⟩

end LedrappierYoung
