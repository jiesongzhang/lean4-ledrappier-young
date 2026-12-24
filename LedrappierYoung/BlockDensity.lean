import LedrappierYoung.Kraft

/-!
# Relative density inside a sequence of finite observations

At almost every centre in a measurable set, restricting the observed
cell to that set eventually costs at most a quadratic factor. The blocks
need neither refine one another nor generate the ambient σ-algebra.
-/

open MeasureTheory Filter InvariantGraphs SmoothDynamics.ConditionalPlaques

namespace LedrappierYoung.Block

/-- A measurable set retains at least an inverse quadratic fraction of
the conditional cell mass at almost every one of its points. -/
theorem density {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (L : Label X) (P : ℕ → Block X)
    {K : Set X} (hK : MeasurableSet K) :
    ∀ᵐ x ∂μ, x ∈ K → ∀ᶠ n in atTop, (P n).mass L.l μ x ≤
      ((n : ℝ) + 1)^2 * (law μ L.l x).real ((P n).cell x ∩ K) := by
  classical
  let A (n : ℕ) : Label X := ⟨L.Y × (P n).I, inferInstance, inferInstance,
    (P n).together L.l, (P n).together_meas L.l L.meas⟩
  let B : Block X := ⟨Bool, inferInstance, inferInstance, inferInstance,
    fun x => if x ∈ K then true else false, Measurable.ite hK measurable_const measurable_const⟩
  let w (x : X) : ℝ := if x ∈ K then 1 else 0
  have hw : Measurable w := Measurable.ite hK measurable_const measurable_const
  have hh (t : Finset X) (hi : Set.InjOn B.read (t : Set X)) : ∑ x ∈ t, w x ≤ 1 := by
    by_cases h : ∃ x ∈ t, x ∈ K
    · obtain ⟨x, hx, hxK⟩ := h
      rw [Finset.sum_eq_single_of_mem x hx]
      · simp [w, hxK]
      · intro y hy hne
        have hyK : y ∉ K := fun h => hne (hi hy hx (by simp [B, h, hxK]))
        exact ite_eq_right hyK
    · rw [Finset.sum_eq_zero fun x hx => show w x = 0 from ite_eq_right (fun h' => h ⟨x, hx, h'⟩)]
      exact zero_le_one
  have h := ae_kraft (μ := μ) A (fun _ => B) (fun _ => w) (fun _ => hw) (fun _ t _ => hh t)
  filter_upwards [h, ae_all_iff.mpr fun n => chain (μ := μ) L.meas (P n) B] with x hx hc hxK
  have he : B.cell x = K := by
    ext y
    simp [cell, B, hxK]
  filter_upwards [hx] with n hn
  rw [show w x = 1 from ite_eq_left hxK] at hn
  rw [← he, ← pair_cell]
  change _ ≤ _ * ((P n).pair B).mass L.l μ x
  rw [hc n, mul_left_comm]
  exact le_mul_of_one_le_right (mass_nonneg L.l (P n) x) hn

end LedrappierYoung.Block
