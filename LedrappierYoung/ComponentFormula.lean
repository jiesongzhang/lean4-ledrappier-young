import LedrappierYoung.EntropyDecomposition
import LedrappierYoung.NeutralFormula

/-!
# Integrating Ledrappier–Young sums over ergodic components

For the forward map and its inverse we use exactly the same ergodic
component at a point. The scalar sum is invariant and integrable.
The individual flags are chosen within each component.
-/

noncomputable section

open MeasureTheory ErgodicTheory.Entropy ProbabilityTheory Bundle Manifold Set Filter
open InvariantGraphs InvariantGraphs.LedrappierYoung

namespace LedrappierYoung

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," X ")" => (fun x : X => TangentSpace I(d) x)

variable {d : ℕ} {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [ChartedSpace V(d) X] [IsManifold I(d) 1 X] [RiemannianBundle TX(d,X)]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X}

/-- A real number given by the weighted sum of dimension increments of
an actual flag, with its rates read from the tangent splitting. -/
def RealizesSum (d : ℕ) {X : Type} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [CompactSpace X] [ChartedSpace V(d) X] [IsManifold I(d) 1 X]
    [RiemannianBundle TX(d,X)] (ν : Measure X) [IsProbabilityMeasure ν]
    (T : X ≃ᵐ X) (h : ℝ) : Prop :=
  ∃ (k : ℕ) (lam : Fin k → ℝ) (U : Set X)
    (W : ∀ x : X, Fin k → Submodule ℝ (TangentSpace I(d) x))
    (q : ℕ) (L : ℕ → Label X) (δ : ℕ → ℝ),
    TangentSpectrum ν T U lam W ∧ UnstableFlag ν T U lam W q L δ ∧
    h = ∑ j : Fin k with 0 < lam j, lam j * (δ (j.val+1) - δ j.val)

theorem EntropyDimensionFormula.sum (H : EntropyDimensionFormula d μ T) :
    RealizesSum d μ T (ksEntropy μ T).toReal ∧
    ((ksEntropy μ T).toReal : EReal) = ksEntropy μ T := by
  obtain ⟨k, lam, U, W, q, L, δ, S, F⟩ := H
  refine ⟨⟨k, lam, U, W, q, L, δ, S, F, ?_⟩, ?_⟩ <;> rw [F.total, EReal.toReal_coe]

/-- The common value of the two sums is integrable. Its real integral
gives the entropy, including for a nonergodic invariant probability. -/
def IntegratedFormula (d : ℕ) {X : Type} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [CompactSpace X] [ChartedSpace V(d) X] [IsManifold I(d) 1 X]
    [RiemannianBundle TX(d,X)] (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X) : Prop :=
  ∃ h : X → ℝ, Integrable h μ ∧ (∀ x, h (T x) = h x) ∧
    (∀ᵐ x ∂μ,
      let ν := ergodicComponentKernel μ T x
      Ergodic T ν ∧ 0 ≤ h x ∧ ksEntropy ν T = (h x : EReal) ∧
        RealizesSum d ν T (h x) ∧ RealizesSum d ν T.symm (h x)) ∧
    ksEntropy μ T.symm = ksEntropy μ T ∧
    ksEntropy μ T = ((∫ x, h x ∂μ : ℝ) : EReal)

/-- Combine the componentwise smooth theorem with a uniform entropy bound. -/
theorem integrated_of_ae_components (ht : MeasurePreserving T μ μ)
    (hbound : ∃ C : ℝ, ∀ (ν : Measure X) [IsProbabilityMeasure ν],
      EntropyDimensionFormula d ν T → ksEntropy ν T ≤ (C : EReal))
    (H : ∀ᵐ x ∂μ, TwoSidedFormula d (ergodicComponentKernel μ T x) T) :
    IntegratedFormula d μ T := by
  let K := ergodicComponentKernel μ T
  let h := fun x => (ksEntropy (K x) T).toReal
  have he := ae_ergodic_ergodicComponentKernel ht
  have hc : ∀ᵐ x ∂μ, ksEntropy (K x) T = (h x : EReal) :=
    H.mono fun _ hx => hx.1.sum.2.symm
  obtain ⟨C, hC⟩ := hbound
  have hm : AEMeasurable h μ := by
    refine (ksEntropy_disintegration ht).1.ennreal_toReal.congr ?_
    exact he.mono fun _ hx => EReal.toReal_toENNReal (ksEntropy_nonneg hx.toMeasurePreserving)
  have hp : 0 ≤ᵐ[μ] h := by
    filter_upwards [he, hc] with x hex hcx
    exact EReal.coe_nonneg.mp (hcx ▸ ksEntropy_nonneg hex.toMeasurePreserving)
  have hi : Integrable h μ := by
    refine Integrable.of_bound hm.aestronglyMeasurable C ?_
    filter_upwards [H, hp, hc] with x hx hpx hcx
    rw [Real.norm_eq_abs, abs_of_nonneg hpx]
    exact EReal.coe_le_coe_iff.mp (hcx.ge.trans (hC _ hx.1))
  refine ⟨h, hi, ?_, ?_, ksEntropy_symm (T := T) ht, ?_⟩
  · intro x
    simp only [h, K, ergodicComponentKernel_comp_apply]
  · filter_upwards [H, he, hc] with x hx hex hcx
    refine ⟨hex, EReal.coe_nonneg.mp (hcx ▸ ksEntropy_nonneg hex.toMeasurePreserving),
      hcx, hx.1.sum.1, ?_⟩
    have hback := hx.2.1.sum.1
    rw [hx.2.2] at hback
    exact hback
  · have hreal : (ENNReal.ofReal (∫ x, h x ∂μ) : EReal) = ((∫ x, h x ∂μ : ℝ) : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left (integral_nonneg_of_ae hp)]
    rw [ksEntropy_eq_lintegral_components ht, ← hreal, ofReal_integral_eq_lintegral_ofReal hi hp]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [hc] with x hx
    change (ksEntropy (K x) T).toENNReal = ENNReal.ofReal (h x)
    rw [hx, EReal.real_coe_toENNReal]

end LedrappierYoung
