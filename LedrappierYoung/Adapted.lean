import LedrappierYoung.TransverseChart

/-!
# Transverse coordinates compatible with the fine partition

To compare ball masses we require the coordinate to be constant on each
fine atom. The pointwise Lipschitz bound only compares points in the same
coarse atom. No control between different coarse atoms is needed.
-/

open MeasureTheory InvariantGraphs

namespace LedrappierYoung

variable {X : Type} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ X} {L F : Label X} {m : ℕ}

def TransverseChart.Adapted (G : TransverseChart μ T L F m) : Prop :=
  (∀ x y, F.l x = F.l y → G.π x = G.π y) ∧
  ∀ᵐ x ∂μ, ∃ C > 0, ∀ y, L.l y = L.l x → dist (G.π y) (G.π x) ≤ C * dist y x

/-- The coordinate and its local expansion law may vary with the accuracy. -/
def AdaptedBound (μ : Measure X) (T : X ≃ X) (L F : Label X) (m : ℕ) (χ : ℝ) : Prop :=
  ∀ r > χ, ∃ G : TransverseChart μ T L F m, G.Adapted ∧ (∫ x, G.φ x ∂μ) < r

theorem AdaptedBound.bound {χ : ℝ} (H : AdaptedBound μ T L F m χ) :
    TransverseBound μ T L F m χ := by
  intro r hr
  obtain ⟨G, _, h⟩ := H r hr
  exact ⟨G, h⟩

end LedrappierYoung
