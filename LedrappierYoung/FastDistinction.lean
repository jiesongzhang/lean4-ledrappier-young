import LedrappierYoung.BackwardControl

/-!
# Recognizing fast leaves by transverse distance

Between the two comparison rates, a zero transverse distance is equivalent
to membership in the fast leaf. At a global upper bound on the expansion
rate the strict fast leaves consist of single points.
-/

open Filter SmoothDynamics.FastLeaves
open scoped Topology

namespace LedrappierYoung

variable {X : Type} [MetricSpace X] {T : X ≃ X} {x y : X}

/-- The lower comparison detects a nonzero transverse distance even
when the leaf cutoff equals the lower comparison exponent. -/
theorem BackwardControl.zero_iff {D a b f C τ : ℝ} (H : BackwardControl T x y D a b f C)
    (hc : 1 ≤ C) (hd : 0 ≤ D) (hb : b ≤ τ) (hf : τ < f) :
    D = 0 ↔ y ∈ leaf T τ x := by
  constructor
  · intro hD
    refine mem_iff_exp_bound.mpr ⟨f, hf, C, zero_le_one.trans hc, Eventually.of_forall fun n => ?_⟩
    rw [mul_comm (-f)]
    simpa only [hD, mul_zero, zero_add, scale] using H.upper n
  · intro hy
    have he : Tendsto (scale (b - f)) atTop (𝓝 0) := by
      unfold scale
      simpa only [Real.exp_nat_mul] using tendsto_pow_atTop_nhds_zero_of_lt_one
        (Real.exp_pos (b - f)).le (Real.exp_lt_one_iff.mpr (sub_neg.mpr (hb.trans_lt hf)))
    have h := ((weighted_dist_tendsto_zero (leaf_antitone hb hy)).add he).const_mul C
    rw [add_zero, mul_zero] at h
    refine le_antisymm (ge_of_tendsto' h fun n => (H.lower n).trans_eq ?_) hd
    rw [mul_assoc, mul_add, scale, scale, scale, ← Real.exp_add,
      ← mul_add, ← sub_eq_add_neg, mul_comm b]

/-- A forward Lipschitz bound rules out distinct points contracting
backwards strictly faster than its logarithm. -/
theorem eq_of_fast_top {τ : ℝ} (ht : ∀ x y, dist (T x) (T y) ≤ Real.exp τ * dist x y)
    (h : y ∈ leaf T τ x) : x = y := by
  apply dist_le_zero.mp
  refine ge_of_tendsto' (weighted_dist_tendsto_zero h) fun n => ?_
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Nat.cast_succ,
      mul_add, mul_one, Real.exp_add, mul_assoc]
    refine ih.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    simpa only [T.apply_symm_apply] using ht (T.symm (T.symm^[n] x)) (T.symm (T.symm^[n] y))

end LedrappierYoung
