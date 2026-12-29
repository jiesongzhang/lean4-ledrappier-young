import LedrappierYoung.NormalizeKernel
import LedrappierYoung.WeightTransport
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.MeasureTheory.Function.FactorsThrough

/-!
# The backward distortion density on a family of leaf measures

The starting kernel is measurable in the label. The weighted one need
only be measurable in the point. Along a fibre its values differ by a
scalar, and normalization restores label measurability almost surely.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set InvariantGraphs
open SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalTower
open scoped ENNReal

namespace LedrappierYoung

variable {X : Type} [mX : MeasurableSpace X] {T : X ≃ᵐ X}
    {J : X → ℝ} {L : Label X} {V : @Kernel X X L.alg mX} [IsSFiniteKernel V]

def weightedFamily (T : X ≃ᵐ X) (L : Label X) (V : @Kernel X X L.alg mX)
    [IsSFiniteKernel V] (J : X → ℝ) : Kernel X X :=
  (V.comap id (measurable_id'' L.le)).withDensity (weight T J)

theorem weightedFamily_apply (hJ : Measurable J) (x : X) :
    weightedFamily T L V J x = (V x).withDensity (weight T J x) :=
  Kernel.withDensity_apply _ (f := weight T J) (measurable_weight T hJ) x

variable [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem weightedFamily_normalize (hJ : Measurable J)
    (hs : ∀ᵐ x ∂μ, ∀ᵐ z ∂V x, Summable (logWeightSeries T J x z))
    (hm : ∀ᵐ x ∂μ, weightedFamily T L V J x univ ≠ 0 ∧ weightedFamily T L V J x univ ≠ ∞) :
    ∃ κ : @Kernel X X L.alg mX, IsMarkovKernel κ ∧ ∀ᵐ x ∂μ,
      κ x = (weightedFamily T L V J x univ)⁻¹ • weightedFamily T L V J x := by
  apply normalize_kernel (L := L) _ hm
  filter_upwards [hs, ae_ae_condExpKernel L.le hs, ae_same_label (μ := μ) L.meas]
    with x hx hy hl
  filter_upwards [hy, hl] with y hy' he
  have heq : V y = V x := by
    ext s h
    exact (V.measurable_coe h).factorsThrough he
  rw [heq] at hy'
  refine ⟨weight T J x y, (weight_pos T J x y).ne', weight_ne_top T J x y, ?_⟩
  rw [weightedFamily_apply hJ, weightedFamily_apply hJ, heq,
    ← withDensity_smul' _ _ (weight_ne_top T J x y)]
  apply withDensity_congr_ae
  filter_upwards [hx, hy'] with z hz hz' using weight_chain hz hz'

omit [StandardBorelSpace X] in
/-- Normalization preserves positivity of the density and all null sets. -/
theorem weightedFamily_equivalent (hJ : Measurable J) {x : X}
    (hm : weightedFamily T L V J x univ ≠ ∞) {α : Measure X}
    (ha : α = (weightedFamily T L V J x univ)⁻¹ • weightedFamily T L V J x) :
    α ≪ V x ∧ V x ≪ α := by
  obtain ⟨h, h'⟩ := weight_equivalent T hJ x (V x)
  rw [← weightedFamily_apply (T := T) (L := L) (V := V) hJ x] at h h'
  rw [ha]
  constructor
  · intro s hs
    rw [smul_apply, smul_eq_mul, h hs, mul_zero]
  · intro s hs
    rw [smul_apply, smul_eq_mul] at hs
    exact h' ((mul_eq_zero.mp hs).resolve_left (ENNReal.inv_ne_zero.mpr hm))

end LedrappierYoung
