import LedrappierYoung.ZeroPast
import LedrappierYoung.FastPartitionTest

/-!
# Conditional measures at zero entropy

The conclusion holds for any measurable label whose fibres consist
of exponential backward asymptotic pairs. The rate may vary with the pair.
-/

open MeasureTheory Set ErgodicTheory.Entropy InvariantGraphs
open SmoothDynamics.FastLeaves SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalTower

namespace LedrappierYoung

variable {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ X} {L : Label X}

/-- The whole conditional probability is a point mass. It suffices
to test pairs within an arbitrary set of full measure. -/
theorem zero_entropy_dirac (ht : MeasurePreserving T μ μ)
    (hi : MeasurePreserving T.symm μ μ) (hz : ksEntropy μ T = 0)
    {W : Set X} (hw : ∀ᵐ x ∂μ, x ∈ W)
    (h : ∀ᵐ x ∂μ, ∀ y ∈ W, L.l x = L.l y → ∃ b : ℝ, 0 < b ∧ y ∈ leaf T b x) :
    ∀ᵐ x ∂μ, L.law μ x = Measure.dirac x := by
  obtain ⟨Y, _, hY, _, he⟩ := zero_entropy_fast_singletons ht hi hz
  filter_upwards [hY, h, ae_ae_condExpKernel L.le (hY.and hw), ae_same_label (μ := μ) L.meas]
    with x hx hleaf hfull hsame
  have hc : id =ᵐ[L.law μ x] fun _ => x := by
    filter_upwards [hfull, hsame] with y hy hyx
    obtain ⟨b, hb, hxy⟩ := hleaf y hy.2 hyx.symm
    exact (he x hx y hy.1 b hb hxy).symm
  let : IsProbabilityMeasure (L.law μ x) := by unfold Label.law; infer_instance
  simpa only [Measure.map_id, Measure.map_const, measure_univ, one_smul] using Measure.map_congr hc

theorem FastPartition.dirac_of_zero_entropy {χ : ℝ} (h : FastPartition μ T χ L)
    (ht : MeasurePreserving T μ μ) (hi : MeasurePreserving T.symm μ μ)
    (hz : ksEntropy μ T = 0) :
    ∀ᵐ x ∂μ, L.law μ x = Measure.dirac x := by
  obtain ⟨W, b, hw, hb, _, hsub, _⟩ := h
  apply zero_entropy_dirac ht hi hz hw
  filter_upwards [hsub] with x hx y _ hy
  obtain ⟨_, _, _, hleaf⟩ := hx
  exact ⟨b, hb, hleaf y hy⟩

end LedrappierYoung
