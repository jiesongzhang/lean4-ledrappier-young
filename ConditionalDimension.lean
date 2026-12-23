import LedrappierYoung.Core
import ShiftModel
import SmoothDynamicsErgodic.ExactDimension

/-!
# Hausdorff dimensions of the two conditional measures

The two KS entropies are taken in EReal, so the proof first shows that they
are finite. Both dimension identities include zero entropy and are about
the conditional laws on plaques. They do not give an ambient dimension formula
for the invariant measure.
-/

open MeasureTheory ErgodicTheory.Entropy ErgodicTheory.Multifractal
open SmoothDynamics.Subordinate SmoothDynamics.LocalDimension
open SmoothDynamicsErgodic

namespace InvariantGraphs.LedrappierYoung

/-- Exact local dimension, and both the full-set and positive-set definitions
of the Hausdorff dimension of a measure. -/
def Exact {Z : Type} [MetricSpace Z] [MeasurableSpace Z] (ν : Measure Z) (d : ℝ) : Prop :=
  (∀ᵐ y ∂ν, HasLocalDimension ν y d) ∧
  measureDimH ν = ENNReal.ofReal d ∧ measureLowerDimH ν = ENNReal.ofReal d

section Product
variable {X Y : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {f : X ≃ X} {g : Y ≃ Y} {μ : Measure (X × Y)} [IsProbabilityMeasure μ]
    {ρf ρs εf εs : ℝ} {F U : Label (X × Y)} {h s : ℝ}

theorem Formula.exact (H : Formula μ f g εf εs ρf ρs F U h s) :
    ∀ᵐ x ∂μ, Exact (F.law μ x) ((h - s) / -Real.log ρf) ∧
      Exact (U.law μ x) ((h - s) / -Real.log ρf + s / -Real.log ρs) :=
  (exact_on_plaques F.meas (H.dimensions.mono fun _ hx => hx.1)).and
    (exact_on_plaques U.meas (H.dimensions.mono fun _ hx => hx.2))

/-- The entropy increments expressed in the notation of Theorem C′.
Here χ₁ > χ₂ > 0 are the two metric expansion rates. -/
theorem Formula.increments (H : Formula μ f g εf εs ρf ρs F U h s)
    (ht : Ergodic (f.prodCongr g) μ)
    (hρ : 0 < ρf) (hsep : ρf < ρs) (hlt : ρs < 1) :
    let χ₁ := -Real.log ρf
    let χ₂ := -Real.log ρs
    ∃ h₁ h₂ δ₁ δ₂ : ℝ, (h₂ : EReal) = ksEntropy μ (f.prodCongr g) ∧
      ((h₂ - h₁ : ℝ) : EReal) = ksEntropy (μ.map Prod.snd) g ∧
      ObservationData μ (f.prodCongr g) F h₁ ∧ ObservationData μ (f.prodCongr g) U h₂ ∧
      0 ≤ h₁ ∧ h₁ ≤ h₂ ∧ 0 ≤ δ₁ ∧ δ₁ ≤ δ₂ ∧
      h₁ = χ₁ * δ₁ ∧ h₂ - h₁ = χ₂ * (δ₂ - δ₁) ∧
      h₂ = χ₁ * δ₁ + χ₂ * (δ₂ - δ₁) ∧
      ∀ᵐ x ∂μ, Exact (F.law μ x) δ₁ ∧ Exact (U.law μ x) δ₂ := by
  have hf := neg_pos.mpr (Real.log_neg hρ (hsep.trans hlt))
  have hu := neg_pos.mpr (Real.log_neg (hρ.trans hsep) hlt)
  have h₀ := PartialEntropy.oneStep_nonneg H.fastObs.step
  have hle := ObservationData.entropy_le ht.toMeasurePreserving H.nested H.fastObs H.fullObs
  have hs : 0 ≤ s := by simpa only [sub_sub_cancel] using (sub_nonneg.mpr hle)
  refine ⟨h - s, h, (h - s) / -Real.log ρf, (h - s) / -Real.log ρf + s / -Real.log ρs,
    H.total, ?_, H.fastObs, H.fullObs, h₀, hle, div_nonneg h₀ hf.le,
    le_add_of_nonneg_right (div_nonneg hs hu.le), ?_, ?_, ?_, H.exact⟩
  · rw [sub_sub_cancel, H.slow]
  · exact (mul_div_cancel₀ _ hf.ne').symm
  · rw [sub_sub_cancel, add_sub_cancel_left, mul_div_cancel₀ _ hu.ne']
  · rw [add_sub_cancel_left, mul_div_cancel₀ _ hf.ne', mul_div_cancel₀ _ hu.ne',
      sub_add_cancel]

/-- A version that takes just the dynamics and the metric bounds. -/
theorem product_exact (ht : Ergodic (f.prodCongr g) μ)
    (he : 0 < εf) (he' : 0 < εs) (hρ : 0 < ρf) (hsep : ρf < ρs) (hlt : ρs < 1)
    (hfwd : ∀ x y, ρf * dist (f x) (f y) ≤ dist x y)
    (hgwd : ∀ x y, ρs * dist (g x) (g y) ≤ dist x y)
    (hc : ContractsPast f εf ρf) (hd : ContractsPast g εs ρs) :
    ∃ F U h s, Formula μ f g εf εs ρf ρs F U h s ∧
      ∀ᵐ x ∂μ, Exact (F.law μ x) ((h - s) / -Real.log ρf) ∧
        Exact (U.law μ x) ((h - s) / -Real.log ρf + s / -Real.log ρs) := by
  obtain ⟨F, U, h, s, H⟩ := product ht he he' hρ hsep hlt hfwd hgwd hc hd
  exact ⟨F, U, h, s, H, H.exact⟩

end Product

open ShiftModel
attribute [local instance] PiNat.metricSpace

/-- A concrete nonconformal example. Both alphabets carry their discrete
topologies and Borel σ-algebras. No dynamical assumption beyond ergodicity
of the joining under the indicated transformation is required. -/
theorem shift_square {A B : Type} [Fintype A] [Fintype B]
    [TopologicalSpace A] [TopologicalSpace B] [DiscreteTopology A] [DiscreteTopology B]
    [MeasurableSpace A] [MeasurableSpace B] [BorelSpace A] [BorelSpace B]
    [StandardBorelSpace A] [StandardBorelSpace B]
    {μ : Measure (Space A × Space B)} [IsProbabilityMeasure μ]
    (ht : Ergodic ((square A).prodCongr (shift B)) μ) :
    ∃ F U h s, Formula μ (square A) (shift B) (1/2) 1 (1/4) (1/2) F U h s ∧
      ∀ᵐ x ∂μ, Exact (F.law μ x) ((h - s) / Real.log 4) ∧
        Exact (U.law μ x) ((h - s) / Real.log 4 + s / Real.log 2) := by
  have H := product_exact ht (by norm_num : (0:ℝ) < 1/2) zero_lt_one
    (by norm_num : (0:ℝ) < 1/4) (by norm_num : (1:ℝ)/4 < 1/2) (by norm_num)
    square_forward shift_forward (square_contracts A) (shift_contracts B)
  simpa only [one_div, Real.log_inv, neg_neg] using H

end InvariantGraphs.LedrappierYoung
