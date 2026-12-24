import LedrappierYoung.BothDirections
import LedrappierYoung.OnePositive

/-!
# One positive and one negative rate

A direct application to a two-rate spectrum of arbitrary multiplicities.
The dimensions below concern conditional laws in the two time directions.
-/

noncomputable section

open MeasureTheory ErgodicTheory ErgodicTheory.Entropy Bundle Manifold Set Filter
open InvariantGraphs InvariantGraphs.LedrappierYoung
open SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open scoped Matrix.Norms.L2Operator Topology

namespace LedrappierYoung

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," X ")" => (fun x : X => TangentSpace I(d) x)

variable {d : ℕ} {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [ChartedSpace V(d) X] [IsManifold I(d) 1 X] [RiemannianBundle TX(d,X)]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X}

/-- Every exponent has a vector realizing its opposite in reverse time.
The realizing vector need not be the one given in the hypothesis. -/
theorem RiemannianFormula.opposite (H : RiemannianFormula d μ T) :
    ∀ᵐ x ∂μ, ∀ r : ℝ,
      (∃ v : TangentSpace I(d) x, v ≠ 0 ∧ HasRate (tangentNorm d T x v) r) →
      ∃ v : TangentSpace I(d) x, v ≠ 0 ∧ HasRate (tangentNorm d T.symm x v) (-r) := by
  obtain ⟨_, _, _, _, _, _, _, S, _⟩ := H
  filter_upwards [S.full] with x hx r hr
  obtain ⟨v, hv, h⟩ := hr
  obtain ⟨i, hi⟩ := (S.rates x hx).forward v hv
  obtain ⟨w, hw, _, he⟩ := (S.rates x hx).realized i
  rw [tendsto_nhds_unique h.2 hi.2]
  exact ⟨w, hw, he⟩

variable [IsContinuousRiemannianBundle V(d) TX(d,X)] [IsRiemannianManifold I(d) X]

/-- Conditional dimensions of both signs from the forward spectrum alone. -/
theorem ledrappier_young_saddle (ht : Ergodic T μ)
    (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    {α : ℝ} (hh : ChartHolder d T α) {u s : ℝ} (hu : 0 < u) (hs : s < 0)
    (hr : ∀ᵐ x ∂μ, ∀ r : ℝ,
      ((∃ v : TangentSpace I(d) x, v ≠ 0 ∧ HasRate (tangentNorm d T x v) r) ↔ r = u ∨ r = s)) :
    ∃ du ds : ℝ, 0 ≤ du ∧ 0 ≤ ds ∧
      ksEntropy μ T = ((u * du : ℝ) : EReal) ∧
      ksEntropy μ T = (((-s) * ds : ℝ) : EReal) ∧
      (∃ L : Label X, FastPartition μ T.toEquiv u L) ∧
      (∃ L : Label X, FastPartition μ T.symm.toEquiv (-s) L) ∧
      (∀ L : Label X, FastPartition μ T.toEquiv u L → ∀ᵐ x ∂μ, Exact (L.law μ x) du) ∧
      (∀ L : Label X, FastPartition μ T.symm.toEquiv (-s) L → ∀ᵐ x ∂μ, Exact (L.law μ x) ds) := by
  have hn : NoZeroRate d μ T := by
    filter_upwards [hr] with x hx v hv h
    exact ((hx 0).mp ⟨v, hv, h⟩).elim hu.ne hs.ne'
  obtain ⟨H, G, hks⟩ := ledrappier_young_both ht hf hi hh hn
  have hpos := H.one_positive hu <| by
    filter_upwards [hr] with x hx r h
    rw [hx, or_iff_left (hs.trans h).ne']
  have hneg := G.one_positive (neg_pos.mpr hs) <| by
    filter_upwards [hr, H.opposite, G.opposite] with x hx ha hb r h
    constructor
    · intro e
      have ht := ((hx (-r)).mp (hb r e)).resolve_left ((neg_neg_of_pos h).trans hu).ne
      rw [← ht, neg_neg]
    · rintro rfl
      exact ha s ((hx s).mpr (.inr rfl))
  obtain ⟨du, hdu, heu, hLu, hau⟩ := hpos
  obtain ⟨ds, hds, hes, hLs, has⟩ := hneg
  exact ⟨du, ds, hdu, hds, heu, hks.symm.trans hes, hLu, hLs, hau, has⟩

end LedrappierYoung
