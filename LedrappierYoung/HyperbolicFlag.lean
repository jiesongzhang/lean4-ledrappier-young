import LedrappierYoung.SpectralPast
import LedrappierYoung.ChartFormula

/-!
# The entropy formula on the flag cut out by a single observed past

The regular core, observation, labels, dimensions and their increments
are outputs. Every positive exponent occurs exactly once. On the common
core a label identifies points with the same past on one fast leaf.
-/

open MeasureTheory Set Filter ErgodicTheory Metric
open InvariantGraphs InvariantGraphs.LedrappierYoung ErgodicTheory.Entropy
open scoped Matrix.Norms.L2Operator NNReal

namespace LedrappierYoung

open Recurrent

variable {X : Type} [MeasurableSpace X] [MetricSpace X] {μ : Measure X}
    {d k : ℕ} {T : X ≃ᵐ X} {A : X → Matrix (Fin d) (Fin d) ℝ}
    {U : Set X} {lam : Fin k → ℝ} {rank : Finset (Fin k) → ℕ}
    {E : Fin k → X → Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    {D : X → Set X} {p : X → X → EuclideanSpace ℝ (Fin d)}
    {f : X → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {B K M α u ζ : ℝ} {q : ℕ} {τ χ t : ℕ → ℝ} {idx : ℕ → Fin k}

local notation "mat" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)

variable [IsProbabilityMeasure μ] [CompactSpace X] [BorelSpace X]

/-- All spectral levels share the same countable observation and the same
regular core. The equality criterion concerns the conditional measure
of the final label. -/
def HyperbolicFlag (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ X)
    (U : Set X) (lam : Fin k → ℝ) (rank : Finset (Fin k) → ℕ) : Prop :=
  ∃ (q : ℕ) (τ χ t : ℕ → ℝ) (idx : ℕ → Fin k) (ℓ : ℝ), SpectralCuts lam q τ χ t idx ℓ ∧
    ∃ (m : ℕ) (w : X → ℕ × (Fin m → ℤ)) (V W : Set X) (L : ℕ → Label X) (δ : ℕ → ℝ),
      Measurable w ∧ BoundedBranches T w ∧ (∃ s > 0, PastDecay μ T w s) ∧ V ⊆ U ∧
      Tower μ T w V q τ χ W L ∧ FlagFormula μ T L q χ δ ∧
      (∀ i, i < q → δ (i+1) - δ i ≤ (rank {idx i} : ℝ)) ∧
      let R := ∑ i ∈ Finset.range q, χ (i+1) * rank {idx i}
      ksEntropy μ T ≤ (R : EReal) ∧
      (ksEntropy μ T = (R : EReal) ↔ δ q = ∑ i ∈ Finset.range q, (rank {idx i} : ℝ))

namespace RegularSplitting

variable (R : RegularSplitting μ T A U k lam E rank)
    {L N J K' : ℝ≥0} {m : ℕ} {π : X → Fin m → ℝ}

include R in
/-- A bi-Lipschitz coordinate into a finite-dimensional space suffices for
the observation. It need not be related to the Lyapunov coordinates. -/
theorem hyperbolic_flag (ht : Ergodic T μ)
    (hk : 1 ≤ K) (hK : ∀ x ∈ U, ‖A x‖ ≤ K ∧ ‖(A x)⁻¹‖ ≤ K)
    (P : AmbientCharts T.toEquiv U D p f B)
    (F : AmbientDerivative U f (fun x => mat (backwardGen A T x)) M α)
    (hu : 0 < u) (hs : u ≤ 1) (hball : ∀ x ∈ U, closedBall x u ⊆ D x)
    (hT : LipschitzWith L T) (hi : LipschitzWith N T.symm)
    (hπ : LipschitzWith K' π) (hj : AntilipschitzWith J π)
    (hp : ∃ i, 0 < lam i) (hn : ∀ i, lam i ≠ 0) :
    HyperbolicFlag μ T.toEquiv U lam rank := by
  obtain ⟨q, τ, χ, t, idx, H⟩ := spectral_cuts R.strict hp hn (Real.log (max 1 (L:ℝ)))
  obtain ⟨w, s, hs₀, hw, hbr, hd⟩ := R.contracting_past ht hk hK P F hu hs hball hT hπ hj H
  have hflag := R.delayed_flag ht hk hK P F hu hs hball hT H (half_pos hs₀)
  have hi' : ∃ M : ℝ, 0 < M ∧ ∀ x y, dist (T.symm x) (T.symm y) ≤ M * dist x y :=
    ⟨max 1 (N:ℝ), zero_lt_one.trans_le (le_max_left _ _), fun x y =>
      (hi.dist_le_mul x y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)⟩
  have hmesh := HasMesh.of_bilipschitz hπ hj (isCompact_range hπ.continuous).isBounded
  obtain ⟨V,W,A',hsub,hW,δ,hδ,hr⟩ := hflag.formula ht hi.continuous hi' hw hbr hd
    (half_lt_self hs₀) R.set R.full H.count (H.last.trans hs₀) hmesh
  have hR := entropy_bound_of_flag hδ hr fun i hi => (max_lt_iff.mp (H.gap i hi)).1
  refine ⟨q, τ, χ, t, idx, _, H, m, w, V, W, A', δ, hw, hbr, ⟨s, hs₀, hd⟩, hsub, hW, hδ,
    fun i hi => ?_, ?_⟩
  · simpa only [levelRank_succ] using hr i hi
  · simpa only [levelRank_succ] using hR

end RegularSplitting
end LedrappierYoung
