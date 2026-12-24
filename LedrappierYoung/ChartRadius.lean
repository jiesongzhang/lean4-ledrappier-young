import LedrappierYoung.TemperedRadius

/-!
# Simultaneous size and Hölder bounds for chart radii

A single tempered radius controls both errors. On the unit interval,
using the smaller exponent gives the larger power of the radius.
-/

open MeasureTheory

namespace LedrappierYoung

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {T : X ≃ X} {B : X → ℝ} {α ε η D : ℝ}

/-- A cost with bounded logarithmic jumps in backward time admits a
slowly varying chart radius satisfying both local smallness conditions. -/
theorem chart_radius (ht : MeasurePreserving T μ μ) (hi : MeasurePreserving T.symm μ μ)
    (hB : Measurable B) (hb : ∀ x, 1 ≤ B x)
    (hj : ∀ᵐ x ∂μ, |Real.log (B (T.symm x)) - Real.log (B x)| ≤ D)
    (hα : 0 < α) (hε : 0 < ε) (hη : 0 < η) :
    ∃ (ρ : X → ℝ) (E : Set X), Measurable ρ ∧ (∀ x, 0 < ρ x) ∧ (∀ x, ρ x ≤ 1) ∧
      MeasurableSet E ∧ (∀ᵐ x ∂μ, x ∈ E) ∧ (∀ x, T x ∈ E ↔ x ∈ E) ∧
      (∀ x ∈ E, B x * ρ x ^ α ≤ ε) ∧ (∀ x ∈ E, B x * ρ x ≤ 1) ∧
      (∀ x, |Real.log (ρ (T x)) - Real.log (ρ x)| ≤ η) ∧
      ∀ x (n : ℕ), ρ x * scale (-η) n ≤ ρ (T.symm^[n] x) := by
  have hj' : ∀ᵐ x ∂μ, |Real.log (B (T x)) - Real.log (B x)| ≤ D := by
    filter_upwards [ht.quasiMeasurePreserving.ae hj] with x hx
    rwa [T.symm_apply_apply, abs_sub_comm] at hx
  obtain ⟨ρ, E, hm, hp, hu, hE, he, hinv, hsmall, hs, hpast⟩ :=
    tempered_radius ht hi hB (ae_of_all _ hb) hj' (lt_min zero_lt_one hα)
      (lt_min zero_lt_one hε) hη
  have bound (x) (hx : x ∈ E) {a : ℝ} (ha : min 1 α ≤ a) :
      B x * ρ x ^ a ≤ min 1 ε :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge (hp x) (hu x) ha)
      (zero_le_one.trans (hb x))).trans (hsmall x hx)
  refine ⟨ρ, E, hm, hp, hu, hE, he, hinv, ?_, ?_, hs, hpast⟩
  · exact fun x hx => (bound x hx (min_le_right _ _)).trans (min_le_right _ _)
  · intro x hx
    simpa only [Real.rpow_one] using (bound x hx (min_le_left _ _)).trans (min_le_left _ _)

end LedrappierYoung
