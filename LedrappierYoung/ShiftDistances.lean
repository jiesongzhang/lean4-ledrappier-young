import LedrappierYoung.RecurrentDigits
import LedrappierYoung.RecurrentShift

/-!
# Exact backward distances in a common binary past

The two factors contract by different ratios. The matching forward
Lipschitz bounds give the reverse inequalities for each factor, and
the strict past contributes zero to the two initial distances.
-/

open InvariantGraphs.ShiftModel SmoothDynamics.Subordinate

namespace LedrappierYoung.Fast.ShiftExample

attribute [local instance] PiNat.metricSpace

private theorem backward_exact {X : Type} [MetricSpace X] {T : X ≃ X}
    {x y : X} {b : ℝ} (hb : 0 < b)
    (hf : ∀ p q, 1 / b * dist (T p) (T q) ≤ dist p q)
    (hc : y ∈ contracting T (1 / b) x) (n : ℕ) :
    dist (T.symm^[n] x) (T.symm^[n] y) = scale (-Real.log b) n * dist x y := by
  rw [scale, Real.exp_nat_mul, Real.exp_neg, Real.exp_log hb, ← one_div]
  refine le_antisymm (by rw [mul_comm]; exact hc n) ?_
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine (mul_le_mul_of_nonneg_left ih (one_div_pos.mpr hb).le).trans ?_
    simpa only [Equiv.apply_symm_apply] using
      hf (T.symm (T.symm^[n] x)) (T.symm (T.symm^[n] y))

private theorem backward_pair (x : BinaryPair) (n : ℕ) :
    doubleShift.symm^[n] x = ((square Bool).symm^[n] x.1, (shift Bool).symm^[n] x.2) := by
  change (Prod.map (square Bool).symm (shift Bool).symm)^[n] x = _
  rw [Prod.map_iterate]
  rfl

/-- On each past atom the two future distances scale exactly by
`4^(-n)` and `2^(-n)` in the product metric. -/
theorem shift_distances {x y : BinaryPair}
    (h : ∀ j : ℕ, dist (doubleShift.symm^[j] x) (doubleShift.symm^[j] y) < 1 / 2)
    (n : ℕ) :
    dist (doubleShift.symm^[n] x) (doubleShift.symm^[n] y) =
      max (scale (-Real.log 4) n * dist x.1.1 y.1.1)
        (scale (-Real.log 2) n * dist x.2.1 y.2.1) := by
  have hd (j : ℕ) : dist ((square Bool).symm^[j] x.1) ((square Bool).symm^[j] y.1) < 1 / 2 ∧
      dist ((shift Bool).symm^[j] x.2) ((shift Bool).symm^[j] y.2) < 1 / 2 := by
    have he := h j
    rw [backward_pair, backward_pair, Prod.dist_eq, max_lt_iff] at he
    exact he
  have hfast := square_contracts Bool x.1 y.1 fun j => (hd j).1
  have hslow := shift_contracts Bool x.2 y.2 fun j => (hd j).2.trans (by norm_num)
  obtain ⟨h₁, h₂⟩ := strict_pasts_of_close h
  have hx : dist x.1 y.1 = dist x.1.1 y.1.1 := by
    rw [Prod.dist_eq, h₁, dist_self, max_eq_left dist_nonneg]
  have hy : dist x.2 y.2 = dist x.2.1 y.2.1 := by
    rw [Prod.dist_eq, h₂, dist_self, max_eq_left dist_nonneg]
  rw [backward_pair, backward_pair, Prod.dist_eq, ← hx, ← hy]
  exact congrArg₂ max (backward_exact (by norm_num) square_forward hfast n)
    (backward_exact zero_lt_two shift_forward hslow n)

end LedrappierYoung.Fast.ShiftExample
