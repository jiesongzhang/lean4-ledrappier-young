import LedrappierYoung.Bands
import LedrappierYoung.AdaptiveFormula
import LedrappierYoung.NearLipschitz

/-!
# A flag from backward rates alone on a given past

Cutoffs interlace the positive rates. At step i+1 the only pairs used
are in the same past and the same coarse fast leaf. Their distance
estimates determine the finer equivalence relation, the recurrent
contraction blocks, and both transverse estimates for the entropy proof.
-/

open MeasureTheory Set InvariantGraphs InvariantGraphs.LedrappierYoung
open SmoothDynamics.Subordinate SmoothDynamics.FastLeaves

namespace LedrappierYoung.Recurrent

variable {X I : Type} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ X} {w : X → I} {U : Set X} {q : ℕ} {τ χ : ℕ → ℝ} {rank : ℕ → ℕ}

/-- The cutoff at index zero bounds the logarithm of the forward
Lipschitz constant. Each other cutoff is below its own rate and above
the next rate. No chart classifications or partitions are supplied. -/
structure BackwardFlag (μ : Measure X) (T : X ≃ X) (w : X → I) (U : Set X)
    (q : ℕ) (τ χ : ℕ → ℝ) (rank : ℕ → ℕ) : Prop where
  measurable : MeasurableSet U
  full : ∀ᵐ x ∂μ, x ∈ U
  invariant : ∀ x, T x ∈ U ↔ x ∈ U
  top : ∀ x y, dist (T x) (T y) ≤ Real.exp (τ 0) * dist x y
  gap : ∀ i, i < q → max 0 (τ (i+1)) < χ (i+1)
  bands : ∀ i, i < q → Band T U (relation T w τ (i+1)) (rank (i+1)) (χ (i+1)) (τ i)

namespace BackwardFlag

variable (H : BackwardFlag μ T w U q τ χ rank)
include H

theorem interlace (i : ℕ) (hi : i < q) : τ (i+1) < τ i :=
  ((max_lt_iff.mp (H.gap _ hi)).2).trans (H.bands _ hi).1

theorem finer (i : ℕ) (hi : i < q) (x y : X) :
    relation T w τ i x y ↔ relation T w τ (i+1) x y ∧ y ∈ leaf T (τ i) x := by
  cases i with
  | zero =>
    change x = y ↔ (_ ∧ y ∈ leaf T (τ 1) x) ∧ y ∈ leaf T (τ 0) x
    exact ⟨by rintro rfl; exact ⟨⟨rfl, mem_self ..⟩, mem_self ..⟩,
      fun h => eq_of_fast_top H.top h.2⟩
  | succ i =>
    exact ⟨fun h => ⟨⟨h.1, leaf_antitone (H.interlace _ hi).le h.2⟩, h.2⟩,
      fun h => ⟨h.1.1, h.2⟩⟩

variable [IsProbabilityMeasure μ]

theorem data : Data μ T w U q τ χ := by
  refine ⟨H.measurable, H.full, H.invariant, ?_, fun i _ hi => (H.interlace _ hi).le, ?_⟩
  · rintro (_ | i) hi hiq
    · omega
    exact H.gap i hiq
  · rintro (_ | i) hi hiq
    · omega
    exact (H.bands _ hiq).blocks (fun _ _ hp hl => ⟨hp, hl⟩)

theorem charts (i : ℕ) (hi : i < q) :
    BackwardCharts μ T U (relation T w τ (i+1)) (relation T w τ i)
      (rank (i+1)) (χ (i+1)) :=
  (H.bands _ hi).charts (fun x _ y _ => H.finer i hi x y)

theorem mixed : MixedCoordinates μ T w U q τ χ rank :=
  fun i hi => Or.inr (H.charts i hi)

variable [CompactSpace X] [BorelSpace X] [MeasurableSpace I] [StandardBorelSpace I] [Countable I]

/-- Terminal membership is the only extra block condition for the full
formula. It is automatic at negative terminal cutoff. -/
theorem formula (ht : Ergodic T μ) (hi : Continuous T.symm) (hw : Measurable w)
    (hbr : BoundedBranches T w) (hq : 1 ≤ q) (htm : TerminalBlock μ T w U (τ q))
    (hmesh : HasMesh X) :
    ∃ E L, Tower μ T w U q τ χ E L ∧ ∃ δ, FlagFormula μ T L q χ δ ∧
      ∀ i, i < q → δ (i+1) - δ i ≤ (rank (i+1) : ℝ) :=
  H.data.formula_of_mixed ht hi hw hbr hq htm hmesh H.mixed

theorem realize (ht : Ergodic T μ) (hi : Continuous T.symm) (hw : Measurable w)
    (hbr : BoundedBranches T w) (hq : 1 ≤ q) (htm : TerminalBlock μ T w U (τ q))
    (hmesh : HasMesh X) {s : ℝ} (hclear : ClearPast μ T w U s) :
    Realized μ T w U q τ χ rank s := by
  obtain ⟨E, L, H, hd⟩ := H.formula ht hi hw hbr hq htm hmesh
  exact H.realized ht hi hclear hd

end BackwardFlag
end LedrappierYoung.Recurrent
