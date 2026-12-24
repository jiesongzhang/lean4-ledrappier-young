import LedrappierYoung.BinaryFormula
import LedrappierYoung.RecurrentFormula
import LedrappierYoung.RecurrentShift
import LedrappierYoung.RecurrentDigits

/-!
# A two-level flag constructed by recurrence

On a pair of binary shifts at speeds two and one, the first fast
relation fixes the entire slow sequence. Both transverse charts have
one real coordinate. This example uses the same recurrent construction
as the general theorem and does not supply any previous flag.
-/

open MeasureTheory Set InvariantGraphs InvariantGraphs.LedrappierYoung
open InvariantGraphs.ShiftModel SmoothDynamics.Subordinate SmoothDynamics.FastLeaves

namespace LedrappierYoung.Fast.ShiftExample

attribute [local instance] PiNat.metricSpace

noncomputable def cutoffs (i : ℕ) : ℝ := if i = 1 then Real.log 2 else -1

variable {μ : Measure BinaryPair} [IsProbabilityMeasure μ] {I : Type}
    {a : BinaryPair → I}

private theorem fine_eq (hf : ∀ x y, a x = a y → dist x y < 1/2) :
    Recurrent.relation doubleShift a cutoffs 1 = pairFine a := by
  funext x y
  apply propext
  change (_ ∧ y ∈ leaf doubleShift (Real.log 2) x) ↔ _
  exact ⟨fun h => ⟨h.1, slow_eq_of_leaf h.2⟩, fun h => ⟨h.1, leaf_of_slow_eq hf h.1 h.2⟩⟩

private theorem coarse_eq (a : BinaryPair → I) :
    Recurrent.relation doubleShift a cutoffs 2 =
      fun x y => past doubleShift a x = past doubleShift a y := by
  funext x y
  apply propext
  change (_ ∧ y ∈ leaf doubleShift (-1) x) ↔ _
  refine and_iff_left ?_
  apply mem_iff_exp_bound.mpr
  refine ⟨0, by norm_num, Metric.diam (univ : Set BinaryPair), Metric.diam_nonneg,
    Filter.Eventually.of_forall fun n => ?_⟩
  rw [neg_zero, zero_mul, Real.exp_zero, mul_one]
  exact Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)

/-- The cutoff at log 2 distinguishes strict fast contraction. The
negative cutoff allows the entire past class at the terminal level. -/
theorem recurrent_data (hf : ∀ x y, a x = a y → dist x y < 1/2) :
    Recurrent.Data μ doubleShift a univ 2 cutoffs exponents := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨MeasurableSet.univ, ae_of_all _ (fun _ => mem_univ _), fun _ => Iff.rfl, ?_, ?_, ?_⟩
  · intro i hi hi'
    rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
    · exact max_lt (Real.log_pos (by norm_num)) (Real.log_lt_log (by norm_num) (by norm_num))
    · exact max_lt h₂ (show (-1 : ℝ) < Real.log 2 by linarith)
  · intro i hi hi'
    obtain rfl : i = 1 := by omega
    exact (show (-1:ℝ) ≤ Real.log 2 by linarith)
  · intro i hi hi'
    rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
    · exact first_blocks hf
    · exact second_blocks hf

theorem recurrent_coordinates (hf : ∀ x y, a x = a y → dist x y < 1/2) :
    Recurrent.Coordinates μ doubleShift a univ 2 cutoffs exponents (fun _ => 1) := by
  intro i hi
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · rw [Nat.zero_add, fine_eq hf]
    exact first_digits hf
  · rw [show 1 + 1 = (2:ℕ) from rfl, coarse_eq, fine_eq hf]
    exact second_digits hf

/-- Construct a common observation with boundary clearance. Every ergodic
joining satisfies both dimension identities and both individual rank bounds. -/
theorem recurrent_binary (ht : Ergodic doubleShift μ) :
    ∃ k : ℕ, ∃ a : BinaryPair → Fin k → Bool, Measurable a ∧
      Recurrent.ClearPast μ doubleShift a univ (Real.log 2 / 2) ∧
      ∃ E L, Recurrent.Tower μ doubleShift a univ 2 cutoffs exponents E L ∧
        ∃ δ, FlagFormula μ doubleShift L 2 exponents δ ∧
          ∀ i, i < 2 → δ (i+1) - δ i ≤ 1 := by
  have hi : Continuous doubleShift.symm :=
    (((shift_inverse Bool).comp (shift_inverse Bool)).comp continuous_fst).prodMk
      ((shift_inverse Bool).comp continuous_snd)
  let f : BinaryPair ≃ᵐ BinaryPair := ⟨doubleShift, ht.measurable, hi.measurable⟩
  obtain ⟨k, a, ha, hf, hclear⟩ := Recurrent.exists_clear (show (0:ℝ) < 1/2 by norm_num)
    (half_pos (Real.log_pos (show (1:ℝ) < 2 by norm_num))) ht.toMeasurePreserving
    (MeasurePreserving.symm f ht.toMeasurePreserving) univ
  refine ⟨k, a, ha, hclear, ?_⟩
  simpa only [Nat.cast_one] using (recurrent_data hf).formula ht hi ha (BoundedBranches.of_finite _ _) (by decide)
    (Recurrent.TerminalBlock.of_negative μ doubleShift a univ (show cutoffs 2 < 0 by
      norm_num [cutoffs])) binary_mesh (recurrent_coordinates hf)

end LedrappierYoung.Fast.ShiftExample
