module

public import SmoothDynamics.EntropyDimension
public import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Ring

/-!
# Explicit rates for a single expanding scale

The summable losses needed to discard exceptional sets may be chosen polynomially,
so that they make no contribution to the exponential rate.
-/

@[expose] public section

open Filter SmoothDynamics.GrowthTransport
open scoped Topology

namespace InvariantGraphs.SingleRate

/-- Geometric scaling has exactly the logarithmic rate of the common ratio. -/
theorem pow_rate {ρ : ℝ} (hρ : 0 < ρ) : HasRate (fun n : ℕ ↦ ρ ^ n) (Real.log ρ) := by
  refine ⟨Eventually.of_forall fun n ↦ pow_pos hρ n, ?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Real.log_pow, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_pos.mpr hn).ne', one_mul]

/-- The weights `(n + 1)⁻²` are positive, decreasing, summable and subexponential. -/
theorem exists_slow : ∃ w : ℕ → ℝ, (∀ n, 0 < w n) ∧ Antitone w ∧ Summable w ∧
    HasRate w 0 := by
  let v (n : ℕ) : ℝ := ((n : ℝ) ^ 2)⁻¹
  have hsum : Summable v := Real.summable_nat_pow_inv.mpr (by decide)
  have hv : HasRate v 0 := by
    refine ⟨?_, ?_⟩
    · filter_upwards [eventually_gt_atTop 0] with n hn
      exact inv_pos.mpr (pow_pos (Nat.cast_pos.mpr hn) 2)
    have ht : Tendsto (fun n : ℕ ↦ Real.log n / (n : ℝ)) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    have hl := ht.const_mul (-2)
    rw [mul_zero] at hl
    apply hl.congr
    intro n
    simp only [v, Real.log_inv, Real.log_pow, Nat.cast_ofNat, div_eq_inv_mul]
    ring
  refine ⟨fun n ↦ v (n + 1), fun n ↦ ?_, ?_, (summable_nat_add_iff 1).mpr hsum, hv.succ⟩
  · exact inv_pos.mpr (pow_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) 2)
  · intro i j hij
    exact (inv_anti₀ (pow_pos (Nat.cast_pos.mpr (Nat.succ_pos i)) 2)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.succ_le_succ hij)) 2))

end InvariantGraphs.SingleRate
