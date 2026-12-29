import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Ring
import SmoothDynamics.FastLeaves

/-!
# Backward distortion weights

The weight compares the Jacobian products along two backward orbits.
Its measurability and positivity hold everywhere. On the summability
domain it transforms under the dynamics and under a change of centre.
-/

open Filter SmoothDynamics.FastLeaves
open scoped ENNReal

namespace LedrappierYoung

variable {X : Type} [MeasurableSpace X]

/-- Logarithmic distortion at the (n+1)-st backward iterate. -/
noncomputable def logWeightSeries (T : X ≃ᵐ X) (J : X → ℝ) (x y : X) (n : ℕ) : ℝ :=
  J (T.symm^[n + 1] x) - J (T.symm^[n + 1] y)

/-- Relative Jacobian density on a leaf, with value one off the summability domain. -/
noncomputable def weight (T : X ≃ᵐ X) (J : X → ℝ) (x y : X) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (∑' n, logWeightSeries T J x y n))

theorem measurable_weight (T : X ≃ᵐ X) {J : X → ℝ} (hJ : Measurable J) :
    Measurable (fun p : X × X => weight T J p.1 p.2) := by
  have hm : Measurable (fun p : X × X => ∑' n, logWeightSeries T J p.1 p.2 n) := by
    refine Measurable.tsum (f := fun n (p : X × X) => logWeightSeries T J p.1 p.2 n) ?_
    intro n
    have hn := hJ.comp (T.symm.measurable.iterate (n + 1))
    exact (hn.comp measurable_fst).sub (hn.comp measurable_snd)
  exact hm.exp.ennreal_ofReal

theorem weight_pos (T : X ≃ᵐ X) (J : X → ℝ) (x y : X) :
    0 < weight T J x y :=
  ENNReal.ofReal_pos.mpr (Real.exp_pos _)

theorem weight_ne_top (T : X ≃ᵐ X) (J : X → ℝ) (x y : X) :
    weight T J x y ≠ ∞ :=
  ENNReal.ofReal_ne_top

@[simp] theorem weight_self (T : X ≃ᵐ X) (J : X → ℝ) (x : X) :
    weight T J x x = 1 := by
  simp [weight, logWeightSeries]

variable {T : X ≃ᵐ X} {J : X → ℝ} {x y z : X}

/-- The Jacobian at the integration point cancels after changing variables. -/
theorem weight_step (h : Summable (logWeightSeries T J x y)) :
    weight T J (T x) (T y) * ENNReal.ofReal (Real.exp (J y)) =
      ENNReal.ofReal (Real.exp (J x)) * weight T J x y := by
  have htail : (fun n => logWeightSeries T J (T x) (T y) (n + 1)) =
      logWeightSeries T J x y := by
    funext n
    change J (T.symm^[n + 1] (T.symm (T x))) - J (T.symm^[n + 1] (T.symm (T y))) =
      J (T.symm^[n + 1] x) - J (T.symm^[n + 1] y)
    rw [T.symm_apply_apply, T.symm_apply_apply]
  have hzero : logWeightSeries T J (T x) (T y) 0 = J x - J y := by
    simp [logWeightSeries]
  have he : (∑' n, logWeightSeries T J (T x) (T y) n) =
      J x - J y + ∑' n, logWeightSeries T J x y n := by
    rw [tsum_eq_zero_add' (f := logWeightSeries T J (T x) (T y)) (by rw [htail]; exact h),
      hzero, htail]
  unfold weight
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add, ← Real.exp_add, he, add_right_comm (J x - J y), sub_add_cancel]

/-- Changing the base point multiplies the density by a constant. -/
theorem weight_chain (h : Summable (logWeightSeries T J x z))
    (g : Summable (logWeightSeries T J y z)) :
    weight T J x z = weight T J x y * weight T J y z := by
  have he : (∑' n, logWeightSeries T J x y n) =
      (∑' n, logWeightSeries T J x z n) - ∑' n, logWeightSeries T J y z n := by
    rw [← h.tsum_sub g]
    exact tsum_congr fun n => by unfold logWeightSeries; ring
  unfold weight
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, he, sub_add_cancel]

theorem summable_logWeightSeries_of_bound {C r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (h : ∀ᶠ n : ℕ in atTop, ‖logWeightSeries T J x y n‖ ≤ C * r ^ n) :
    Summable (logWeightSeries T J x y) :=
  Summable.of_norm_bounded_eventually_nat
    ((summable_geometric_of_lt_one hr hr').mul_left C) h

variable [PseudoMetricSpace X]

/-- A Hölder estimate along the pair suffices. Its constant can grow
exponentially as long as contraction dominates that growth. -/
theorem summable_logWeightSeries_of_holder {r C D α b : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hα : 0 < α) (hb : b < r * α)
    (hd : ∀ᶠ n : ℕ in atTop, dist (T.symm^[n] x) (T.symm^[n] y) ≤
      C * Real.exp (-r * n))
    (hJ : ∀ᶠ n : ℕ in atTop, ‖J (T.symm^[n] x) - J (T.symm^[n] y)‖ ≤
      D * Real.exp (b * n) * dist (T.symm^[n] x) (T.symm^[n] y) ^ α) :
    Summable (logWeightSeries T J x y) := by
  let u (n : ℕ) := J (T.symm^[n] x) - J (T.symm^[n] y)
  apply (summable_nat_add_iff (f := u) 1).mpr
  refine Summable.of_norm_bounded_eventually_nat
    ((Real.summable_exp_nat_mul_iff.mpr (sub_neg.mpr hb)).mul_left (D * C ^ α)) ?_
  filter_upwards [hd, hJ] with n hn hj
  refine hj.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hn hα.le)
    (mul_nonneg hD (Real.exp_pos _).le)).trans_eq ?_)
  rw [Real.mul_rpow hC (Real.exp_pos _).le, ← Real.exp_mul,
    show (n : ℝ) * (b - r * α) = b * n + -r * n * α by ring, Real.exp_add]
  ring

/-- In particular a uniform Hölder estimate works on every fast leaf
with nonnegative cutoff. -/
theorem summable_logWeightSeries_of_leaf {a D α : ℝ} (ha : 0 ≤ a)
    (hy : y ∈ leaf T.toEquiv a x) (hD : 0 ≤ D) (hα : 0 < α)
    (hJ : ∀ᶠ n : ℕ in atTop, ‖J (T.symm^[n] x) - J (T.symm^[n] y)‖ ≤
      D * dist (T.symm^[n] x) (T.symm^[n] y) ^ α) :
    Summable (logWeightSeries T J x y) := by
  obtain ⟨r, hr, C, hC, hd⟩ := mem_iff_exp_bound.mp hy
  apply summable_logWeightSeries_of_holder hC hD hα (mul_pos (ha.trans_lt hr) hα) hd
  simpa only [zero_mul, Real.exp_zero, mul_one] using hJ

end LedrappierYoung
