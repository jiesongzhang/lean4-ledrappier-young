import LedrappierYoung.Adapted

/-!
# Transverse coordinates with Hölder control on measurable sets

The coordinate need only satisfy a Hölder estimate between points of the
same coarse atom in a common measurable set. The sets cover almost every
center, and the Hölder constant may depend on the center.
-/

open MeasureTheory InvariantGraphs

namespace LedrappierYoung

variable {X : Type} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ X} {L F : Label X} {m : ℕ} {χ : ℝ}

/-- For every rate `r` above `χ`, choose a chart constant on fine atoms and
an exponent `α` in `(0, 1]`. The mean log expansion must be below `α * r`
to account for the change of scale under the Hölder estimate. The chart,
exponent and countable family of measurable sets may all depend on `r`. -/
def HolderBound (μ : Measure X) (T : X ≃ X) (L F : Label X) (m : ℕ) (χ : ℝ) : Prop :=
  ∀ r > χ, ∃ (G : TransverseChart μ T L F m) (α : ℝ) (K : ℕ → Set X),
    0 < α ∧ α ≤ 1 ∧ (∫ x, G.φ x ∂μ) < α * r ∧
    (∀ x y, F.l x = F.l y → G.π x = G.π y) ∧
    (∀ k, MeasurableSet (K k)) ∧
    ∀ᵐ x ∂μ, ∃ k, x ∈ K k ∧ ∃ C : ℝ, 0 < C ∧ ∀ y ∈ K k, L.l y = L.l x →
      dist (G.π y) (G.π x) ≤ C * dist y x ^ α

/-- Adapted charts give exponent one on the whole space. -/
theorem AdaptedBound.holder (H : AdaptedBound μ T L F m χ) : HolderBound μ T L F m χ := by
  intro r hr
  obtain ⟨G, ⟨hF, hL⟩, hφ⟩ := H r hr
  refine ⟨G, 1, fun _ => Set.univ, one_pos, le_rfl, by simpa only [one_mul] using hφ,
    hF, fun _ => MeasurableSet.univ, ?_⟩
  filter_upwards [hL] with x hx
  obtain ⟨C, hC, h⟩ := hx
  refine ⟨0, Set.mem_univ x, C, hC, fun y _ hy => ?_⟩
  rw [Real.rpow_one]
  exact h y hy

/-- For positive rates the Hölder expansion threshold implies the ordinary
transverse bound, so the existing entropy increment estimate applies. -/
theorem HolderBound.bound (H : HolderBound μ T L F m χ) (hχ : 0 < χ) :
    TransverseBound μ T L F m χ := by
  intro r hr
  obtain ⟨G, α, _, _, hα, hφ, _⟩ := H r hr
  exact ⟨G, hφ.trans_le (mul_le_of_le_one_left (hχ.trans hr).le hα)⟩

end LedrappierYoung
