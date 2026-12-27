import LedrappierYoung.WeightedTube
import LedrappierYoung.NeutralSpectral
import LedrappierYoung.NeutralFlag
import LedrappierYoung.SubordinateFormula

/-!
# Local disk formula across the zero exponent

A single observation determines the atoms and their relative interiors.
On its last fast slices a preliminary contraction estimate suffices for
the delayed positive charts. Separate grids adapted to successively
narrower neutral bands recover the entropy of this fixed last label.
-/

open MeasureTheory Set Filter ErgodicTheory Metric
open InvariantGraphs InvariantGraphs.LedrappierYoung ErgodicTheory.Entropy
open scoped Matrix.Norms.L2Operator NNReal

namespace LedrappierYoung.RegularSplitting

open Recurrent

variable {X : Type} [MeasurableSpace X] [MetricSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] [CompactSpace X] [BorelSpace X]
    {d k : ℕ} {T : X ≃ᵐ X} {A : X → Matrix (Fin d) (Fin d) ℝ}
    {U : Set X} {lam : Fin k → ℝ} {rank : Finset (Fin k) → ℕ}
    {E : Fin k → X → Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    {D : X → Set X} {p : X → X → EuclideanSpace ℝ (Fin d)}
    {f : X → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {B K M α u : ℝ} {q : ℕ} {τ χ t : ℕ → ℝ} {idx : ℕ → Fin k}
    (R : RegularSplitting μ T A U k lam E rank)

local notation "mat" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)

include R

/-- The final cutoff is positive. Only pairs on the same fast leaf
inside a past atom need to satisfy the initial contraction estimate. -/
theorem neutral_disk_formula {I : Type} [MeasurableSpace I] [StandardBorelSpace I] [Countable I]
    {L N : ℝ≥0} (ht : Ergodic T μ)
    (hk : 1 ≤ K) (hK : ∀ x ∈ U, ‖A x‖ ≤ K ∧ ‖(A x)⁻¹‖ ≤ K)
    (P : AmbientCharts T.toEquiv U D p f B)
    (F : AmbientDerivative U f (fun x => mat (backwardGen A T x)) M α)
    (hu : 0 < u) (hs : u ≤ 1) (hball : ∀ x ∈ U, closedBall x u ⊆ D x)
    (hT : LipschitzWith L T) (hi : LipschitzWith N T.symm) (hmesh : HasMesh X)
    (H : PositiveCuts lam q τ χ t idx (Real.log (max 1 (L:ℝ))))
    {β s : ℝ} (hβ : 0 < β) (hsmall : ∀ i, i < q → β < χ (i+1))
    {w : X → I} (hw : Measurable w) (hbr : BoundedBranches T.toEquiv w)
    (hc : ClearPast μ T.toEquiv w univ β) (htau : 0 < τ q) (hr : τ q < s)
    (hB : Blocks μ T.toEquiv w univ (τ q) s) {m : ℕ}
    (hn : NeutralGrids μ T.toEquiv (τ q) m) :
    DiskFormulaAt (0 < ·) μ T.toEquiv U lam E rank w := by
  have hflag := R.positive_delayed_flag ht hk hK P F hu hs hball hT H htau
  have hi' : ∃ M : ℝ, 0 < M ∧ ∀ x y, dist (T.symm x) (T.symm y) ≤ M * dist x y :=
    ⟨max 1 (N:ℝ), zero_lt_one.trans_le (le_max_left _ _), fun x y =>
      (hi.dist_le_mul x y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)⟩
  obtain ⟨V, W, A', hV, hW, δ, hδ, hdim⟩ := hflag.formula_of_neutral_blocks ht
    hi.continuous hi' hw hbr R.set R.full H.count htau hr hB hmesh hn
  have hdisk := R.disks_of_tower ht hk hK P F hu hs hball hi.continuous H hβ hc hW
  exact R.disk_formula_of_tower (last := (0 < ·)) H htau hβ hw hsmall hV hW hδ
    (fun i hi => by simpa only [levelRank_succ] using hdim i hi) hdisk

/-- Positive and neutral rates can coexist. The last positive band
determines the observation, while the zero band proves the KS endpoint. -/
theorem mixed_disks (ht : Ergodic T μ)
    (hT : Continuous T) (hi : Continuous T.symm)
    (hK : ∀ x, ‖A x‖ ≤ K ∧ ‖(A x)⁻¹‖ ≤ K)
    (P : AmbientCharts T.toEquiv univ D p f B)
    (F : AmbientDerivative univ f (fun x => mat (backwardGen A T x)) M α)
    (hu : 0 < u) (hball : ∀ x, closedBall x u ⊆ D x)
    (hp : ∃ i, 0 < lam i) {j : Fin k} (hz : lam j = 0) :
    ∃ (m : ℕ) (w : X → ℕ × (Fin m → ℤ)), DiskFormulaAt (0 < ·) μ T.toEquiv U lam E rank w := by
  obtain ⟨L, N, m, π, J, J', hL, hN, hπ, hj, hk, P', F'⟩ :=
    R.ambient_data hT hi hK P F hu hball
  have hb (x : X) (_ : x ∈ U) : closedBall x (min u 1) ⊆ D x :=
    (closedBall_subset_closedBall (min_le_left _ _)).trans (hball x)
  have hmesh := HasMesh.of_bilipschitz hπ hj (isCompact_range hπ.continuous).isBounded
  obtain ⟨q, τ, χ, t, idx, H⟩ := positive_cuts R.strict hp (Real.log (max 1 (L:ℝ)))
  obtain ⟨htau, hfast⟩ := H.neutral_gap R.strict hz
  obtain ⟨β, hβ, hsmall⟩ := H.clearance_rate
  obtain ⟨w, s, hs, hw, hbr, hc, hd⟩ :=
    R.clear_neutral_observation ht (le_max_left _ _) hk P' F' (lt_min hu zero_lt_one)
      (min_le_right _ _) hb hL hN hπ hj H htau hβ
  have hn := R.neutral_grids ht (le_max_left _ _) hk P' F' (lt_min hu zero_lt_one)
    (min_le_right _ _) hb hL hπ hj j hz hfast
  exact ⟨m, w, R.neutral_disk_formula ht (le_max_left _ _) hk P' F' (lt_min hu zero_lt_one)
    (min_le_right _ _) hb hL hN hmesh H hβ hsmall hw hbr hc htau hs hd hn⟩

end LedrappierYoung.RegularSplitting
