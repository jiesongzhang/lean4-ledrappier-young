import LedrappierYoung.BackwardCharts
import LedrappierYoung.PowerModulus

/-!
# Hölder regularity of transverse coordinates on large sets

For each exponent strictly between zero and one, select a single chart
using a sufficiently narrow band of backward rates. The chart stays fixed
as the exceptional measure tends to zero. The Hölder constant may grow.
-/

open Filter MeasureTheory

namespace LedrappierYoung

variable {X : Type} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ X} {U : Set X} {coarse fine : X → X → Prop} {m : ℕ} {χ : ℝ}

/-- On a set of arbitrarily large measure the transverse coordinate is
uniformly Hölder for regular pairs in the same coarse plaque. -/
theorem BackwardCharts.holder (H : BackwardCharts μ T U coarse fine m χ)
    (hχ : 0 < χ) {α : ℝ} (hα : 0 < α) (hα' : α < 1) :
    ∃ π : X → Fin m → ℝ, Measurable π ∧ (∀ x, ‖π x‖ ≤ 1) ∧
      (∀ x ∈ U, ∀ y ∈ U, fine x y → π x = π y) ∧
      (∀ x ∈ U, ∀ y ∈ U, coarse x y → π x = π y → fine x y) ∧
      ∀ β > (0 : ℝ), ∃ (K : Set X) (C : ℝ), MeasurableSet K ∧ μ.real Kᶜ < β ∧
        0 < C ∧ ∀ x ∈ K, x ∈ U → ∀ y ∈ K, y ∈ U → coarse x y →
          dist (π x) (π y) ≤ C * dist x y ^ α := by
  have hdiv : χ < χ / α := (lt_div_iff₀ hα).mpr (mul_lt_of_lt_one_right hχ hα')
  obtain ⟨r, hχr, hr⟩ := exists_between hdiv
  obtain ⟨f, hfχ, hh⟩ := H
  obtain ⟨a, b, t, p, ha, haχ, hχb, hbf, ht, hp, hf, hpr⟩ :=
    exists_pad_balance hχ hfχ hχr
  have hab := (haχ.trans hχb).le
  have hbp : b < p := lt_of_le_of_lt (le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr hab) ht.le)) hp
  have hαp := ((lt_div_iff₀' hα).mp hr).trans (hχb.trans hbp)
  obtain ⟨π, hm, hπ, hconst, hsep, hpair⟩ := hh a b ha haχ hχb hbf
  refine ⟨π, hm, hπ, hconst, hsep, fun β hβ => ?_⟩
  obtain ⟨K, C, hK, hμ, hc, h⟩ := hpair β hβ
  have hc' := zero_lt_one.trans_le hc
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (pad_scales ha hab hbf ht hp hf hpr (show 0 < C * (C + 1) by positivity))
  obtain ⟨B, hB, hpow⟩ := power_modulus (hχ.trans hχr) hα hαp N
  refine ⟨K, B, hK, hμ, hB, fun x hx hxu y hy hyu hxy => ?_⟩
  apply hpow _ _ dist_nonneg
  · rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans ((add_le_add (hπ x) (hπ y)).trans_eq (by norm_num))
  · intro n hn hd
    obtain ⟨k, hk⟩ := hN n hn
    exact ((h x hx hxu y hy hyu hxy).padding hc k hd).trans_lt hk

end LedrappierYoung
