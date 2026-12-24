import LedrappierYoung.LocalSections
import LedrappierYoung.ShiftControl
import LedrappierYoung.ShiftDistances
import LedrappierYoung.DigitBounds
import LedrappierYoung.BinaryFormula

/-!
# Backward distance bands for the two binary shifts

Each chart reads a single future. The first chart is used on pairs
contracting strictly faster than log 3. For the second chart the fast
displacement contributes an error of order 4^(-n). The proof does not
supply the classes of either coordinate or a one-step expansion law.
-/

open MeasureTheory Set SmoothDynamics.Subordinate SmoothDynamics.FastLeaves
open InvariantGraphs.ShiftModel

namespace LedrappierYoung.Fast.ShiftExample

attribute [local instance] PiNat.metricSpace

variable {μ : Measure BinaryPair} [IsProbabilityMeasure μ]

noncomputable def bandCut (i : ℕ) : ℝ :=
  if i = 0 then Real.log 5 else if i = 1 then Real.log 3 else -1

private theorem backward_digits {coarse : BinaryPair → BinaryPair → Prop} {χ σ f : ℝ}
    {U : Set BinaryPair} (hgap : f ≤ χ + Real.log 2)
    {u : BinaryPair → ℕ → Bool} (hu : Measurable u)
    (hd : ∀ x y, coarse x y → ∀ n : ℕ,
      scale (-χ) n * dist (u x) (u y) ≤
        dist (doubleShift.symm^[n] x) (doubleShift.symm^[n] y) ∧
      dist (doubleShift.symm^[n] x) (doubleShift.symm^[n] y) ≤
        max (scale (-χ) n * dist (u x) (u y)) (scale (-f) n)) :
    RateBand doubleShift U coarse 1 χ σ f := by
  intro r b _ hr hb _
  obtain ⟨g, C, hC, hm, hbound, _, hl, hcode⟩ := digit_bounds (sub_pos.mpr hr)
  refine ⟨fun x _ => g (u x), fun _ => C, Measurable.of_eval fun _ => hm.comp hu,
    fun x => by simpa only [pi_norm_const, Real.norm_eq_abs] using hbound (u x),
    measurable_const, fun _ => hC, ?_⟩
  intro x _ y _ h
  rw [dist_pi_const]
  exact shift_control hr hb hgap hC dist_nonneg dist_nonneg (hl (u x) (u y))
    (hcode _ _) (fun n => (hd x y h n).1) (fun n => (hd x y h n).2)

/-- Verify the two bands before constructing the measurable flag. -/
theorem binary_sections :
    Recurrent.LocalSections μ doubleShift univ (fun _ => 1/4) 2 bandCut exponents (fun _ => 1) := by
  have close (x y : BinaryPair) (h : Recurrent.Tracks doubleShift (fun _ => 1/4) x y) :
      ∀ n : ℕ, dist (doubleShift.symm^[n] x) (doubleShift.symm^[n] y) < 1/2 :=
    fun n => (h n).trans_lt (by norm_num)
  have h23 : Real.log 2 < Real.log 3 := Real.log_lt_log zero_lt_two (by norm_num)
  have h34 : Real.log 3 < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
  have h45 : Real.log 4 < Real.log 5 := Real.log_lt_log (by norm_num) (by norm_num)
  have h₀ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨MeasurableSet.univ, ae_of_all _ fun _ => mem_univ _, fun _ => Iff.rfl, by decide,
    ?_, ?_, ?_, ?terminal⟩
  case terminal =>
    refine ⟨univ, MeasurableSet.univ, by simp, fun x _ _ y _ h => ?_⟩
    exact mem_iff_exp_bound.mpr ⟨0, by norm_num [bandCut], 1/4, by norm_num,
      Filter.Eventually.of_forall fun n => by simpa using h n⟩
  · intro x y
    change dist (square Bool x.1, shift Bool x.2) (square Bool y.1, shift Bool y.2) ≤
      Real.exp (Real.log 5) * dist x y
    rw [Prod.dist_eq, (show dist x y = max (dist x.1 y.1) (dist x.2 y.2) from Prod.dist_eq),
      Real.exp_log (by norm_num)]
    have hd : 0 ≤ dist x y := dist_nonneg
    rw [Prod.dist_eq] at hd
    apply max_le
    · linarith [square_forward x.1 y.1, le_max_left (dist x.1 y.1) (dist x.2 y.2)]
    · linarith [shift_forward x.2 y.2, le_max_right (dist x.1 y.1) (dist x.2 y.2)]
  · intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact max_lt ((h₀.trans h23).trans h34) h34
    · exact max_lt h₀ ((show (-1:ℝ) < 0 by norm_num).trans h₀)
  intro i hi
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · have h58 : Real.log 5 < Real.log 4 + Real.log 2 := by
      rw [← Real.log_mul (by norm_num : (4:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0)]
      exact Real.log_lt_log (by norm_num) (by norm_num)
    refine ⟨h45, _, h58, fun _ _ => ?_⟩
    refine backward_digits le_rfl (u := fun x => x.1.1) measurable_fst.fst ?_
    intro x y h n
    have he := slow_eq_of_leaf (leaf_antitone h23.le h.2)
    rw [shift_distances (close _ _ h.1), he, dist_self, mul_zero,
      max_eq_left (mul_nonneg (scale_pos _ _).le dist_nonneg)]
    exact ⟨le_rfl, le_max_left _ _⟩
  · have hlog : Real.log 4 = Real.log 2 + Real.log 2 := by
      rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num
    refine ⟨h23, _, h34, fun _ _ => ?_⟩
    refine backward_digits hlog.le (u := fun x => x.2.1) measurable_snd.fst ?_
    intro x y h n
    rw [shift_distances (close _ _ h.1), max_comm]
    exact ⟨le_max_left _ _, max_le_max le_rfl
      (mul_le_of_le_one_right (scale_pos _ _).le (PiNat.dist_le_one _ _))⟩

/-- The full two-level result and relative subordination via backward
distances, for every ergodic joining. -/
theorem backward_binary (ht : Ergodic doubleShift μ) :
    ∃ k : ℕ, ∃ a : BinaryPair → Fin k → Bool, Measurable a ∧
      Recurrent.Realized μ doubleShift a univ 2 bandCut exponents
        (fun _ => 1) (Real.log 2 / 2) := by
  have hi : Continuous doubleShift.symm :=
    (((shift_inverse Bool).comp (shift_inverse Bool)).comp continuous_fst).prodMk
      ((shift_inverse Bool).comp continuous_snd)
  obtain ⟨k, a, ha, _, h⟩ := binary_sections.finite_formula ht hi binary_mesh
    (half_pos (Real.log_pos (show (1:ℝ) < 2 by norm_num))) (ε := 1/4) (by norm_num)
    (fun _ => le_rfl)
  exact ⟨k, a, ha, h⟩

end LedrappierYoung.Fast.ShiftExample
