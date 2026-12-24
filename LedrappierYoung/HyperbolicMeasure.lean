import LedrappierYoung.TangentFormula
import LedrappierYoung.EmptyFlag

/-!
# Ledrappier–Young for hyperbolic measures on compact Riemannian manifolds

The assumptions concern only the manifold, the map, its invariant measure,
and absence of zero growth rates for nonzero tangent vectors. Positive
exponents, when present, give an increasing flag with metric disks and
intrinsic exact conditional dimensions.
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

variable [IsContinuousRiemannianBundle V(d) TX(d,X)] [IsRiemannianManifold I(d) X]

/-- The hyperbolic case, including the empty unstable flag. -/
theorem ledrappier_young_of_chart_estimates (ht : Ergodic T μ)
    (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    {α β : ℝ} (hh : ChartHolder d T α) (hg : ChartHolder d T.symm β)
    (hn : NoZeroRate d μ T) : RiemannianFormula d μ T := by
  obtain ⟨a, O, B, P⟩ := choose_metric_patches (d := d) (X := X)
  obtain ⟨k, lam, E, rank, U, R⟩ := derivative_splitting a ht hf hi
  have S := R.tangent_spectrum hf hi
  have hne : ∀ i, lam i ≠ 0 := by
    obtain ⟨x, hx, hzero⟩ := (S.full.and hn).exists
    intro i h
    obtain ⟨v, hv, hr, _⟩ := (S.rates x hx).realized i
    exact hzero v hv (h ▸ hr)
  by_cases hp : ∃ i, 0 < lam i
  · obtain ⟨_, _, H⟩ := R.manifold_disks P ht hf hi hg hp hne
    obtain ⟨q, L, δ, H'⟩ := R.tangent_flag hi.continuous H
    exact ⟨k, lam, U, _, q, L, δ, S, hne, H'⟩
  · have hneg (i) : lam i < 0 := lt_of_le_of_ne
      (le_of_not_gt (fun h => hp ⟨i, h⟩)) (hne i)
    obtain ⟨_, hz⟩ := R.negative_atomic P ht hf hi hh hneg
    exact ⟨k, lam, U, _, 0, _, _, S, hne, S.empty_flag hneg hz⟩

end LedrappierYoung
