import LedrappierYoung.SpectralTerminal
import LedrappierYoung.SpectralCuts
import LedrappierYoung.DelayedFlag
import LedrappierYoung.RadiusGrid

/-!
# Using the final positive band to fix the observation

The positive levels give local estimates at every precision. When the
last cutoff is negative, its charts also give contraction of the entire
past fibre of a dyadic observation at one precision.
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

/-- The flag numbers its positive levels from one. -/
def levelRank (rank : Finset (Fin k) → ℕ) (idx : ℕ → Fin k) (i : ℕ) :=
  if i = 0 then 0 else rank {idx (i-1)}

@[simp] theorem levelRank_succ (i : ℕ) : levelRank rank idx (i+1) = rank {idx i} := by
  simp [levelRank]

namespace RegularSplitting

theorem LocalEstimates.control {i : Fin k} {a b g v : ℝ}
    (H : LocalEstimates μ T U rank i B u v a b g ζ) :
    LocalControl μ T.toEquiv (rank {i}) v a b g ζ := by
  obtain ⟨Y, ρ, _, _, hY, hf, hv, hm, hp, _, hj, _, _, hc⟩ := H
  refine ⟨Y, ρ, hY, hf, hv, hm, hp, hj, ?_⟩
  intro Z z pairs hZ hz hy htrack heq hl
  exact finite_coordinate finrank_euclideanSpace_fin (hc Z z pairs hZ hz hy htrack heq hl)

variable [IsProbabilityMeasure μ] (R : RegularSplitting μ T A U k lam E rank)
    {L N J K' : ℝ≥0} {m : ℕ} {π : X → Fin m → ℝ}

include R in
/-- All positive levels admit local comparisons independently of the sign
of the terminal cutoff. -/
theorem delayed_flag_of_positive (ht : Ergodic T μ)
    (hk : 1 ≤ K) (hK : ∀ x ∈ U, ‖A x‖ ≤ K ∧ ‖(A x)⁻¹‖ ≤ K)
    (P : AmbientCharts T.toEquiv U D p f B)
    (F : AmbientDerivative U f (fun x => mat (backwardGen A T x)) M α)
    (hu : 0 < u) (hs : u ≤ 1) (hball : ∀ x ∈ U, closedBall x u ⊆ D x)
    (hT : LipschitzWith L T) (H : PositiveCuts lam q τ χ t idx (Real.log (max 1 (L:ℝ))))
    (hζ : 0 < ζ) :
    DelayedFlag μ T.toEquiv q τ χ t (levelRank rank idx) ζ := by
  have htop : (L : ℝ) ≤ Real.exp (τ 0) := (le_max_right _ _).trans
    ((Real.log_le_iff_le_exp (zero_lt_one.trans_le (le_max_left _ _))).mp H.top)
  refine ⟨fun x y => (hT.dist_le_mul x y).trans (mul_le_mul_of_nonneg_right htop dist_nonneg),
    H.gap, H.above, H.margin, ?_⟩
  intro i hi a b ha ha' hb hb'
  rw [levelRank_succ]
  have hχ := (max_lt_iff.mp (H.gap i hi)).1
  rw [H.rates i hi] at hχ ha' hb
  exact (R.local_estimates ht hk hK P F hu hs hball (idx i) hχ (H.faster i hi)
    (H.slower i hi) (max_lt_iff.mp ha).2 ha' hb (hb'.trans (H.margin i hi)) hζ).control

include R in
theorem delayed_flag (ht : Ergodic T μ)
    (hk : 1 ≤ K) (hK : ∀ x ∈ U, ‖A x‖ ≤ K ∧ ‖(A x)⁻¹‖ ≤ K)
    (P : AmbientCharts T.toEquiv U D p f B)
    (F : AmbientDerivative U f (fun x => mat (backwardGen A T x)) M α)
    (hu : 0 < u) (hs : u ≤ 1) (hball : ∀ x ∈ U, closedBall x u ⊆ D x)
    (hT : LipschitzWith L T) (H : SpectralCuts lam q τ χ t idx (Real.log (max 1 (L:ℝ))))
    (hζ : 0 < ζ) :
    DelayedFlag μ T.toEquiv q τ χ t (levelRank rank idx) ζ :=
  R.delayed_flag_of_positive ht hk hK P F hu hs hball hT H.toPositiveCuts hζ

variable [CompactSpace X] [BorelSpace X]

include R in
theorem contracting_past (ht : Ergodic T μ)
    (hk : 1 ≤ K) (hK : ∀ x ∈ U, ‖A x‖ ≤ K ∧ ‖(A x)⁻¹‖ ≤ K)
    (P : AmbientCharts T.toEquiv U D p f B)
    (F : AmbientDerivative U f (fun x => mat (backwardGen A T x)) M α)
    (hu : 0 < u) (hs : u ≤ 1) (hball : ∀ x ∈ U, closedBall x u ⊆ D x)
    (hT : LipschitzWith L T) (hπ : LipschitzWith K' π) (hj : AntilipschitzWith J π)
    (H : SpectralCuts lam q τ χ t idx (Real.log (max 1 (L:ℝ)))) :
    ∃ (w : X → ℕ × (Fin m → ℤ)) (s : ℝ), 0 < s ∧ Measurable w ∧
      BoundedBranches T.toEquiv w ∧ PastDecay μ T.toEquiv w s := by
  obtain ⟨i, hi⟩ : ∃ i, i + 1 = q := ⟨q - 1, by have := H.count; omega⟩
  have hi' : i < q := by omega
  have htau : τ (i+1) < 0 := hi.symm ▸ H.last
  have hχ := (max_lt_iff.mp (H.gap i hi')).1
  have hgap := (H.above i hi').trans (H.margin i hi')
  rw [H.rates i hi'] at hχ hgap
  obtain ⟨a, ha, ha'⟩ := exists_between hχ
  obtain ⟨b, hb, hb'⟩ := exists_between hgap
  obtain ⟨Y, ρ, C, _, hY, hf, _, hm, hp, huρ, hjρ, hC, hc, hd⟩ :=
    R.terminal_decay ht hk hK P F hu hs hball (idx i) hχ (H.faster i hi') (H.slower i hi')
      (htau.trans ha) ha' hb hb' zero_lt_one htau
  obtain ⟨w, hw, hbr, hsmall⟩ := radius_grid (T := T.toEquiv) hT hπ hj hm hp
    (fun x => (huρ x).trans hs) hjρ
  exact ⟨w, a, ha, hw, hbr, Y, C, hY, hf, hC, hc,
    fun x hx y he => hd x hx y (tracks_of_past hsmall he)⟩

end RegularSplitting
end LedrappierYoung
