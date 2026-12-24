import LedrappierYoung.Nonpositive
import LedrappierYoung.BothDirections

/-!
# Positive entropy forces expansion and contraction

We count the distinct exponents using the direct sum, then apply the
zero entropy result to both time directions. In dimension at most two
the two strict signs already exhaust the spectrum.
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

variable {d k : ℕ} {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [ChartedSpace V(d) X] [IsManifold I(d) 1 X] [RiemannianBundle TX(d,X)]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X}
    {a : Choice d X} {O : X → Set X} {B : ℝ} {U : Set X} {lam : Fin k → ℝ}
    {E : Fin k → X → Submodule ℝ V(d)} {rank : Finset (Fin k) → ℕ}

omit [MetricSpace X] [BorelSpace X] [CompactSpace X] in
/-- Each exponent uses at least one dimension of the tangent space. -/
theorem RegularSplitting.count_le {A : X → Matrix (Fin d) (Fin d) ℝ}
    (R : RegularSplitting μ T A U k lam E rank) : k ≤ d := by
  obtain ⟨x, hx⟩ := R.full.exists
  calc
    k = ∑ _ : Fin k, 1 := by simp
    _ ≤ ∑ i : Fin k, rank {i} := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [R.singleton_rank hx]
      exact Nat.one_le_iff_ne_zero.mpr (mt Submodule.finrank_eq_zero.mp (R.nonzero x hx i))
    _ = Module.finrank ℝ (⨆ i ∈ Finset.univ, E i x : Submodule ℝ V(d)) :=
      (R.dimension_sum hx _).symm
    _ ≤ Module.finrank ℝ V(d) := Submodule.finrank_le _
    _ = d := by simp

theorem RegularSplitting.both_signs
    (R : RegularSplitting μ T (gen a T) U k lam E rank)
    (P : MetricPatches a O B) (ht : Ergodic T μ)
    (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    {α : ℝ} (hh : ChartHolder d T α) (hp : 0 < ksEntropy μ T) :
    (∃ i, 0 < lam i) ∧ ∃ j, lam j < 0 := by
  have hn := fun h => hp.ne' (R.one_sign_entropy P ht hf hi hh (hh.inverse hf hi) h)
  constructor
  · by_contra! h
    exact hn (.inl h)
  · by_contra! h
    exact hn (.inr h)

/-- A rate of a nonzero tangent vector at the given point. -/
def HasExponent (d : ℕ) {X : Type} [MetricSpace X]
    [ChartedSpace V(d) X] [RiemannianBundle TX(d,X)] (T : X → X) (x : X) (r : ℝ) : Prop :=
  ∃ v : TangentSpace I(d) x, v ≠ 0 ∧ HasRate (tangentNorm d T x v) r

variable [IsContinuousRiemannianBundle V(d) TX(d,X)] [IsRiemannianManifold I(d) X]

/-- Two rates of opposite signs realized almost everywhere, with no
prior spectral assumption. In low dimension they are the only rates. -/
theorem positive_entropy_spectrum (ht : Ergodic T μ)
    (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    {α : ℝ} (hh : ChartHolder d T α) (hp : 0 < ksEntropy μ T) :
    ∃ u s : ℝ, 0 < u ∧ s < 0 ∧ ∀ᵐ x ∂μ,
      HasExponent d T x u ∧ HasExponent d T x s ∧
        (d ≤ 2 → ∀ r, HasExponent d T x r → r = u ∨ r = s) := by
  obtain ⟨a, O, B, P⟩ := choose_metric_patches (d := d) (X := X)
  obtain ⟨k, lam, E, rank, U, R⟩ := derivative_splitting a ht hf hi
  obtain ⟨⟨i, hu⟩, j, hs⟩ := R.both_signs P ht hf hi hh hp
  refine ⟨_, _, hu, hs, ?_⟩
  filter_upwards [R.full] with x hx
  have H := R.tangent_rates hf hi x hx
  have hex (l) : HasExponent d T x (lam l) := by
    obtain ⟨v, hv, hr, _⟩ := H.realized l
    exact ⟨v, hv, hr⟩
  refine ⟨hex i, hex j, fun hd r hr => ?_⟩
  obtain ⟨v, hv, h⟩ := hr
  obtain ⟨l, hl⟩ := H.forward v hv
  have hne : i ≠ j := fun e => (hs.trans hu).ne (congrArg lam e.symm)
  have hk := R.count_le
  rw [tendsto_nhds_unique h.2 hl.2]
  rcases show l = i ∨ l = j by omega with rfl | rfl <;> simp

end LedrappierYoung
