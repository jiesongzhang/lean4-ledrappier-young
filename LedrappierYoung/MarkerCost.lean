import SmoothDynamicsErgodic.ReturnWindow
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# An integer cost for gaps in past visits

The cost must dominate the waiting time for a marker, change by at most
one per step and be determined by the observed past. A gap starting at
time `j` contributes its length minus `j`. Almost surely every sufficiently
large interval `(j, 2*j)` contains a marker, so the supremum is finite.
-/

open Filter MeasureTheory Set SmoothDynamicsErgodic

namespace LedrappierYoung.Recurrent

variable {X : Type} {T : X ≃ X} {G : Set X}

/-- A starting time `j` witnesses a cost `n` if at least `j+n` consecutive
backward iterates from time `j` avoid the marker. -/
private def markerGaps (T : X ≃ X) (G : Set X) (x : X) : Set ℕ :=
  {n | ∃ j : ℕ, ∀ i : ℕ, j ≤ i → i < 2 * j + n → T.symm^[i] x ∉ G}

private theorem zero_gap (T : X ≃ X) (G : Set X) (x : X) : 0 ∈ markerGaps T G x :=
  ⟨0, fun _ _ h => by omega⟩

/-- Shifting every witness loses at most one unit in either direction.
Unboundedness is shift invariant, so even on exceptional orbits the
natural-number supremum satisfies the jump bound. -/
private theorem gap_jump {s t : Set ℕ} (hs : 0 ∈ s)
    (h : ∀ n : ℕ, n + 1 ∈ s → n ∈ t) (h' : ∀ n : ℕ, n + 1 ∈ t → n ∈ s) :
    sSup s ≤ sSup t + 1 := by
  by_cases hb : BddAbove t
  · apply csSup_le ⟨0, hs⟩
    rintro (_ | n) hn
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (le_csSup hb (h n hn))
  · have hu : ¬BddAbove s := by
      rintro ⟨b, hbound⟩
      apply hb
      refine ⟨b + 1, ?_⟩
      rintro (_ | n) hn
      · exact Nat.zero_le _
      · exact Nat.succ_le_succ (hbound (h' n hn))
    rw [csSup_of_not_bddAbove hu, csSup_of_not_bddAbove hb]
    exact Nat.le_succ _

private theorem marker_shifts (T : X ≃ X) (G : Set X) (x : X) :
    sSup (markerGaps T G (T x)) ≤ sSup (markerGaps T G x) + 1 ∧
    sSup (markerGaps T G x) ≤ sSup (markerGaps T G (T x)) + 1 := by
  have hf : ∀ n : ℕ, n + 1 ∈ markerGaps T G (T x) → n ∈ markerGaps T G x := by
    rintro n ⟨j, hj⟩
    refine ⟨j - 1, fun i h₁ h₂ => ?_⟩
    have h := hj (i + 1) (by omega) (by omega)
    rwa [Function.iterate_succ_apply, T.symm_apply_apply] at h
  have hb : ∀ n : ℕ, n + 1 ∈ markerGaps T G x → n ∈ markerGaps T G (T x) := by
    rintro n ⟨j, hj⟩
    refine ⟨j + 1, ?_⟩
    rintro (_ | i) h₁ h₂
    · omega
    · rw [Function.iterate_succ_apply, T.symm_apply_apply]
      exact hj i (by omega) (by omega)
  exact ⟨gap_jump (zero_gap _ _ _) hf hb, gap_jump (zero_gap _ _ _) hb hf⟩

variable [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

private theorem marker_measurable (hi : Measurable T.symm) (hm : MeasurableSet G) :
    Measurable (fun x => sSup (markerGaps T G x)) := by
  have hs (n : ℕ) : MeasurableSet {x | n ∈ markerGaps T G x} := by
    have he : {x | n ∈ markerGaps T G x} =
        ⋃ j : ℕ, ⋂ i : ℕ, ⋂ (_ : j ≤ i), ⋂ (_ : i < 2*j+n), (T.symm^[i] ⁻¹' G)ᶜ := by
      ext x
      simp only [markerGaps, mem_ofPred_eq, mem_iUnion, mem_iInter, mem_compl_iff, mem_preimage]
    rw [he]
    exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun i =>
      MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => ((hi.iterate i) hm).compl
  let f (n : ℕ) := {x | n ∈ markerGaps T G x}.indicator (fun _ : X => n)
  have he (x : X) : markerGaps T G x = range (fun n => f n x) := by
    ext n
    constructor
    · intro hn
      exact ⟨n, indicator_of_mem (show x ∈ {y | n ∈ markerGaps T G y} from hn) (fun _ => n)⟩
    · rintro ⟨m, rfl⟩
      by_cases hm' : x ∈ {y | m ∈ markerGaps T G y}
      · simpa only [f, indicator_of_mem hm'] using (show m ∈ markerGaps T G x from hm')
      · simpa only [f, indicator_of_notMem hm'] using zero_gap T G x
  simp_rw [he, sSup_range]
  exact Measurable.iSup fun n => measurable_const.indicator (hs n)

private theorem marker_bounded (hi : Ergodic T.symm μ) (hm : MeasurableSet G)
    (hg : 0 < μ G) : ∀ᵐ x ∂μ, BddAbove (markerGaps T G x) := by
  filter_upwards [ReturnWindow.ae_hit hi hm hg] with x hx
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (tendsto_natCast_atTop_atTop.eventually (hx 1 2 zero_lt_one one_lt_two))
  refine ⟨2 * N, ?_⟩
  rintro n ⟨j, hj⟩
  obtain ⟨i, h₁, h₂, hit⟩ := hN (max j N) (le_max_right _ _)
  rw [one_mul] at h₁
  have h₃ : max j N < i := Nat.cast_lt.mp h₁
  have h₄ : i < 2 * max j N := by exact_mod_cast h₂
  by_contra! h
  exact hj i (by omega) (by omega) hit

/-- The marker cost uses only the sequence of past visits. Its jumps
are bounded everywhere and it dominates initial visit-free lengths at
almost every point, without assuming integrability of the waiting time. -/
theorem marker_cost (hi : Ergodic T.symm μ) {G : Set X} (hm : MeasurableSet G)
    (hg : 0 < μ G) :
    ∃ k : X → ℕ, Measurable k ∧ (∀ x, k (T x) ≤ k x + 1 ∧ k x ≤ k (T x) + 1) ∧
      (∀ x y, (∀ n : ℕ, T.symm^[n] x ∈ G ↔ T.symm^[n] y ∈ G) → k x = k y) ∧
      ∀ᵐ x ∂μ, ∀ n : ℕ, (∀ i : ℕ, i < n → T.symm^[i] x ∉ G) → n ≤ k x := by
  refine ⟨fun x => sSup (markerGaps T G x), marker_measurable hi.measurable hm,
    marker_shifts T G, ?_, ?_⟩
  · intro x y he
    apply congrArg sSup
    ext
    simp only [markerGaps, mem_ofPred_eq, he]
  · filter_upwards [marker_bounded hi hm hg] with x hx n hn
    exact le_csSup hx ⟨0, fun i _ h => hn i (by omega)⟩

end LedrappierYoung.Recurrent
