import LedrappierYoung.RecurrentPlaques
import LedrappierYoung.FastExample

/-!
# Recurrent blocks on the binary shift at two speeds

The slow factor provides a lower bound on backward distances at exponent
`log 2`. Strictly faster decay forces agreement of that entire factor. In
a common fine past, this agreement also suffices for decay at `log 4`.
Both contraction estimates hold on the entire space.
-/

open MeasureTheory Filter InvariantGraphs.ShiftModel
open SmoothDynamics.Subordinate SmoothDynamics.FastLeaves

namespace LedrappierYoung.Fast.ShiftExample

attribute [local instance] PiNat.metricSpace

local notation "Ω" => Space Bool × Space Bool
local notation "σ" => system Bool Bool

variable {I : Type} {a : Ω → I} {x y : Ω}

/-- Multiplying the backward distance by `2^n` bounds the original
distance between the slow coordinates. -/
theorem slow_eq_of_leaf (h : y ∈ leaf σ (Real.log 2) x) : x.2 = y.2 := by
  have step (u v : Ω) : dist u.2 v.2 ≤ 2 * dist ((σ).symm u).2 ((σ).symm v).2 := by
    have he := shift_forward ((shift Bool).symm u.2) ((shift Bool).symm v.2)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at he
    change _ ≤ 2 * dist ((shift Bool).symm u.2) ((shift Bool).symm v.2)
    linarith only [he]
  have bound (n : ℕ) : dist x.2 y.2 ≤
      2 ^ n * dist ((σ).symm^[n] x).2 ((σ).symm^[n] y).2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ, mul_assoc]
      exact ih.trans (mul_le_mul_of_nonneg_left (step _ _) (by positivity))
  apply dist_le_zero.mp
  refine ge_of_tendsto' (weighted_dist_tendsto_zero h) fun n => ?_
  rw [mul_comm (Real.log 2), Real.exp_nat_mul, Real.exp_log zero_lt_two, Prod.dist_eq]
  exact (bound n).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))

/-- Within a common past the slow coordinate determines the fast leaf. -/
theorem leaf_of_slow_eq (hf : ∀ x y, a x = a y → dist x y < 1 / 2)
    {x y : Ω} (he : past σ a x = past σ a y) (hs : x.2 = y.2) :
    y ∈ leaf σ (Real.log 2) x := by
  have h := fast_contraction hs (fun n => hf _ _ (congrFun he n))
  refine mem_iff_exp_bound.mpr ⟨Real.log 4, Real.log_lt_log zero_lt_two (by norm_num),
    dist x y, dist_nonneg, .of_forall fun n => ?_⟩
  rw [mul_comm (-Real.log 4), Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num),
    ← one_div]
  exact h n

variable {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem uniform_blocks {b τ : ℝ} (hb : 0 < b)
    (hf : ∀ x y, a x = a y → dist x y < 1 / 2)
    (hc : ∀ x y, past σ a x = past σ a y → y ∈ leaf σ τ x → y ∈ contracting σ (1 / b) x) :
    Recurrent.Blocks μ σ a Set.univ τ (Real.log b) := by
  intro r _ hr
  refine ⟨Set.univ, 1, MeasurableSet.univ, by simp, zero_lt_one, ?_⟩
  intro x _ _ y _ he h n
  have hd : dist x y ≤ 1 := (hf x y (congrFun he 0)).le.trans (by norm_num)
  refine (hc x y he h n).trans (mul_le_mul hd ?_ (by positivity) zero_le_one)
  have hp : (1 / b) ^ n = scale (-Real.log b) n := by
    rw [scale, Real.exp_nat_mul, Real.exp_neg, Real.exp_log hb, one_div]
  rw [hp]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (neg_le_neg hr.le) (Nat.cast_nonneg _))

/-- The first cutoff isolates the fast factor at exponent `log 4`. -/
theorem first_blocks (hf : ∀ x y, a x = a y → dist x y < 1 / 2) :
    Recurrent.Blocks μ σ a Set.univ (Real.log 2) (Real.log 4) :=
  uniform_blocks (by norm_num) hf fun _ _ he h =>
    fast_contraction (slow_eq_of_leaf h) (fun n => hf _ _ (congrFun he n))

/-- The full past atom contracts at exponent `log 2`. -/
theorem second_blocks (hf : ∀ x y, a x = a y → dist x y < 1 / 2) :
    Recurrent.Blocks μ σ a Set.univ (-1) (Real.log 2) :=
  uniform_blocks zero_lt_two hf fun _ _ he _ => slow_contraction (fun n => hf _ _ (congrFun he n))

end LedrappierYoung.Fast.ShiftExample
