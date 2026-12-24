import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Choose

/-!
# Finite windows for a linear cocycle

A compactness argument rules out long, bounded approximate trajectories
whose centres have a prescribed positive size. The window and the error
tolerance are uniform in the base point.
-/

open Filter Metric Set
open scoped Topology

namespace LedrappierYoung

variable {X V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Every solution of the backward linear recurrence that stays in the
unit ball for all integer times vanishes at the origin of time. -/
def NoBounded (T : X ≃ X) (G : X → V →L[ℝ] V) : Prop :=
  ∀ (z : ℤ → X) (v : ℤ → V), (∀ i, z (i + 1) = T.symm (z i)) →
    (∀ i, ‖v i‖ ≤ 1) → (∀ i, v (i + 1) = G (z i) (v i)) → v 0 = 0

variable [MetricSpace X] [CompactSpace X] [FiniteDimensional ℝ V]
    {T : X ≃ X} {G : X → V →L[ℝ] V}

/-- The recurrence is tested only on the interior of a finite window.
A violation on expanding windows would converge along a subsequence
to a nonzero bounded solution of the exact bi-infinite recurrence. -/
theorem NoBounded.window (h : NoBounded T G) (hi : Continuous T.symm)
    (hc : Continuous fun p : X × V => G p.1 p.2) {c : ℝ} (hc0 : 0 < c) :
    ∃ (N : ℕ) (ε : ℝ), 0 < N ∧ 0 < ε ∧ ∀ (z : ℤ → X) (v : ℤ → V),
      (∀ i, |i| < (N : ℤ) → z (i + 1) = T.symm (z i)) →
      (∀ i, |i| ≤ (N : ℤ) → ‖v i‖ ≤ 1) →
      (∀ i, |i| < (N : ℤ) → ‖v (i + 1) - G (z i) (v i)‖ ≤ ε) → ‖v 0‖ < c := by
  by_contra hn
  have bad (n : ℕ) : ∃ (z : ℤ → X) (v : ℤ → V),
      (∀ i, |i| < ((n + 1 : ℕ) : ℤ) → z (i + 1) = T.symm (z i)) ∧
      (∀ i, |i| ≤ ((n + 1 : ℕ) : ℤ) → ‖v i‖ ≤ 1) ∧
      (∀ i, |i| < ((n + 1 : ℕ) : ℤ) → ‖v (i + 1) - G (z i) (v i)‖ ≤ 1 / (n + 1 : ℝ)) ∧
      c ≤ ‖v 0‖ := by
    by_contra hm
    refine hn ⟨n + 1, 1 / (n + 1 : ℝ), by omega, by positivity, ?_⟩
    exact fun z v hz hv he => lt_of_not_ge fun hge => hm ⟨z, v, hz, hv, he, hge⟩
  choose z v hz hv he hge using bad
  let w (n : ℕ) (i : ℤ) := if |i| ≤ ((n + 1 : ℕ) : ℤ) then v n i else 0
  have compact : IsCompact {u : ℤ → V | ∀ i, u i ∈ closedBall (0 : V) 1} :=
    isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  have mem (n : ℕ) : (z n, w n) ∈ (univ : Set (ℤ → X)) ×ˢ
      {u : ℤ → V | ∀ i, u i ∈ closedBall (0 : V) 1} := by
    refine ⟨mem_univ _, fun i => ?_⟩
    rw [mem_closedBall, dist_zero_right]
    change ‖w n i‖ ≤ 1
    unfold w
    split
    · exact hv n i ‹_›
    · simp
  obtain ⟨⟨a, b⟩, hmem, φ, hφ, lim⟩ := (isCompact_univ.prod compact).isSeqCompact mem
  have inside (i : ℤ) : ∀ᶠ n in atTop, |i| < ((φ n + 1 : ℕ) : ℤ) := by
    filter_upwards [hφ.tendsto_atTop (eventually_ge_atTop |i|.toNat)] with n hn'
    change |i|.toNat ≤ φ n at hn'
    omega
  have ha (i : ℤ) : Tendsto (fun n => z (φ n) i) atTop (𝓝 (a i)) :=
    tendsto_pi_nhds.mp lim.fst_nhds i
  have hb (i : ℤ) : Tendsto (fun n => v (φ n) i) atTop (𝓝 (b i)) := by
    refine (tendsto_pi_nhds.mp lim.snd_nhds i).congr' ?_
    filter_upwards [inside i] with n hn'
    exact ite_eq_left hn'.le
  have center : c ≤ ‖b 0‖ := ge_of_tendsto (hb 0).norm (.of_forall fun n => hge (φ n))
  have vanish : b 0 = 0 := by
    apply h a b
    · intro i
      refine tendsto_nhds_unique_of_eventuallyEq (ha (i + 1))
        (hi.continuousAt.tendsto.comp (ha i)) ?_
      exact (inside i).mono fun n hn' => hz (φ n) i hn'
    · intro i
      simpa only [mem_closedBall, dist_zero_right] using hmem.2 i
    · intro i
      have hzero : Tendsto (fun n => 1 / (φ n + 1 : ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
      apply sub_eq_zero.mp
      apply norm_le_zero_iff.mp
      refine le_of_tendsto_of_tendsto
        ((hb (i + 1)).sub (hc.continuousAt.tendsto.comp ((ha i).prodMk_nhds (hb i)))).norm
        hzero ?_
      exact (inside i).mono fun n hn' => he (φ n) i hn'
  rw [vanish, norm_zero] at center
  exact hc0.not_ge center

end LedrappierYoung
