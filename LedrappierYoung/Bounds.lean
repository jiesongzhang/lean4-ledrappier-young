import LedrappierYoung.Transverse
import SmoothDynamics.GraphDimension

/-!
# Dimension bounds for the two increments

The fast conditional law lives in a slice where projection to the first
coordinate is an isometry. The corresponding transverse measure lives
in the second factor. Disintegrating over each family of plaques bounds
both increments by the lower Hausdorff dimensions of the marginals.
All three bounds apply to arbitrary sets of positive outer measure.
-/

open MeasureTheory Set Filter ErgodicTheory.Multifractal ErgodicTheory.Entropy
open SmoothDynamics.LocalDimension SmoothDynamics.Subordinate
open SmoothDynamics.ConditionalPlaques SmoothDynamics.GraphDimension
open scoped ENNReal

namespace InvariantGraphs.LedrappierYoung

/-- Projected conditional measures of common exact dimension give a
lower bound on the lower Hausdorff dimension of the pushforward. -/
theorem lower_map_of_exact {Z Y : Type} [MeasurableSpace Z] [StandardBorelSpace Z]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure Z} [IsProbabilityMeasure μ] {U : Label Z} {π : Z → Y} {d : ℝ}
    (hπ : Measurable π) (h : ∀ᵐ z ∂μ, Exact ((U.law μ z).map π) d) :
    ENNReal.ofReal d ≤ measureLowerDimH (μ.map π) := by
  have hlo : ENNReal.ofReal d ≤ lowerHD (μ.map π) := by
    refine le_iInf fun s => le_iInf fun hs => le_iInf fun hp => ?_
    rw [Measure.map_apply hπ hs] at hp
    have hpos : ∀ᵐ z ∂μ, z ∈ π ⁻¹' s → 0 < U.law μ z (π ⁻¹' s) :=
      ae_pos_on_set U.le (hπ hs)
    obtain ⟨z, hz, hd, hm⟩ := ((frequently_ae_mem_iff.mpr hp.ne').and_eventually
      (h.and hpos)).exists
    rw [← hd.2.2]
    refine iInf₂_le s ?_
    rw [Measure.map_apply hπ hs]
    exact (hm hz).ne'
  exact le_iInf₂ fun _ hs => hlo.trans (lowerHD_le_dimH (pos_iff_ne_zero.mpr hs))

/-- No projection is needed for the ambient estimate. -/
theorem ambient_lower_of_exact {Z : Type} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [StandardBorelSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ] {U : Label Z} {d : ℝ}
    (h : ∀ᵐ z ∂μ, Exact (U.law μ z) d) :
    ENNReal.ofReal d ≤ measureLowerDimH μ := by
  simpa only [Measure.map_id] using
    (lower_map_of_exact (U := U) (μ := μ) (d := d) measurable_id (by
      simpa only [Measure.map_id] using h))

/-- The ambient dimension is an upper bound, even on an infinite-dimensional space. -/
theorem lower_le_space {Z : Type} [MetricSpace Z] [MeasurableSpace Z]
    (ν : Measure Z) [IsProbabilityMeasure ν] :
    measureLowerDimH ν ≤ dimH (univ : Set Z) :=
  iInf₂_le univ (by simp)

section Product
variable {X Y : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {f : X ≃ X} {g : Y ≃ Y} {μ : Measure (X × Y)} [IsProbabilityMeasure μ]
    {ρf ρs εf εs : ℝ} {F U : Label (X × Y)} {h s : ℝ}

/-- On a fast slice the first coordinate preserves the local dimension.
The Hausdorff dimensions of this projected law agree with that exponent. -/
theorem Formula.fast_projection (H : Formula μ f g εf εs ρf ρs F U h s)
    (hslice : ∀ᵐ z ∂μ, ∀ᵐ w ∂F.law μ z, w.2 = z.2) :
    ∀ᵐ z ∂μ, Exact ((F.law μ z).map Prod.fst) ((h - s) / -Real.log ρf) := by
  apply exact_map_on_plaques F.meas measurable_fst
  filter_upwards [H.dimensions, hslice] with z hz hs
  apply hz.1.map_of_ae_dist measurable_fst.aemeasurable zero_lt_one zero_lt_one
  filter_upwards [hs] with w hw
  simp only [Prod.dist_eq, hw, dist_self, max_eq_left dist_nonneg, one_mul, le_refl, and_self]

/-- **Two-rate formula with dimension bounds.** The two nonnegative
increments give entropy by a weighted sum and full plaque dimension by
an unweighted sum. Each increment is realized by an exact-dimensional
projected law. All conclusions use the same witnesses, with no assumption
on dependence of the two coordinates or on the signs of the entropies. -/
theorem product_bounds (hT : Ergodic (f.prodCongr g) μ)
    (he : 0 < εf) (he' : 0 < εs) (hρ : 0 < ρf) (hsep : ρf < ρs) (hlt : ρs < 1)
    (hfwd : ∀ x y, ρf * dist (f x) (f y) ≤ dist x y)
    (hgwd : ∀ x y, ρs * dist (g x) (g y) ≤ dist x y)
    (hc : ContractsPast f εf ρf) (hd : ContractsPast g εs ρs) :
    let χ₁ := -Real.log ρf
    let χ₂ := -Real.log ρs
    ∃ F U h s, Formula μ f g εf εs ρf ρs F U h s ∧
      let γ₁ := (h - s) / χ₁
      let γ₂ := s / χ₂
      0 ≤ γ₁ ∧ 0 ≤ γ₂ ∧
      h - s = χ₁ * γ₁ ∧ s = χ₂ * γ₂ ∧ h = χ₁ * γ₁ + χ₂ * γ₂ ∧
      ENNReal.ofReal γ₁ ≤ measureLowerDimH (μ.map Prod.fst) ∧
      ENNReal.ofReal γ₂ ≤ measureLowerDimH (μ.map Prod.snd) ∧
      ENNReal.ofReal γ₁ ≤ dimH (univ : Set X) ∧
      ENNReal.ofReal γ₂ ≤ dimH (univ : Set Y) ∧
      ENNReal.ofReal (γ₁ + γ₂) ≤ measureLowerDimH μ ∧
      (∀ z w, F.l w = F.l z ↔ U.l w = U.l z ∧ w.2 = z.2) ∧
      (∀ᵐ z ∂μ, Exact (F.law μ z) γ₁ ∧ Exact (U.law μ z) (γ₁ + γ₂) ∧
        Exact ((F.law μ z).map Prod.fst) γ₁ ∧ Exact ((U.law μ z).map Prod.snd) γ₂) := by
  obtain ⟨F, U, h, s, H, hslow, hlabels⟩ :=
    product_transverse_labels hT he he' hρ hsep hlt hfwd hgwd hc hd
  have hslice : ∀ᵐ z ∂μ, ∀ᵐ w ∂F.law μ z, w.2 = z.2 := by
    filter_upwards [ae_same_label (μ := μ) F.meas] with z hz
    filter_upwards [hz] with w hw
    exact ((hlabels z w).mp hw).2
  have hfast := H.fast_projection hslice
  have hf := lower_map_of_exact (U := F) measurable_fst hfast
  have hs := lower_map_of_exact (U := U) measurable_snd hslow
  have hf' := neg_pos.mpr (Real.log_neg hρ (hsep.trans hlt))
  have hs' := neg_pos.mpr (Real.log_neg (hρ.trans hsep) hlt)
  have h₀ := PartialEntropy.oneStep_nonneg H.fastObs.step
  have hle := ObservationData.entropy_le hT.toMeasurePreserving H.nested H.fastObs H.fullObs
  have hs₀ : 0 ≤ s := by simpa only [sub_sub_cancel] using sub_nonneg.mpr hle
  have : IsProbabilityMeasure (μ.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (μ.map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
  refine ⟨F, U, h, s, H, div_nonneg h₀ hf'.le, div_nonneg hs₀ hs'.le,
    (mul_div_cancel₀ _ hf'.ne').symm, (mul_div_cancel₀ _ hs'.ne').symm, ?_,
    hf, hs, hf.trans (lower_le_space _), hs.trans (lower_le_space _),
    ambient_lower_of_exact (U := U) (H.exact.mono fun _ hx => hx.2), hlabels, ?_⟩
  · rw [mul_div_cancel₀ _ hf'.ne', mul_div_cancel₀ _ hs'.ne', sub_add_cancel]
  · filter_upwards [H.exact, hfast, hslow] with z hz hx hy using ⟨hz.1, hz.2, hx, hy⟩

end Product
end InvariantGraphs.LedrappierYoung
