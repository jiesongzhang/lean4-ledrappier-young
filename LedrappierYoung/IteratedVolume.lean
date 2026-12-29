import LedrappierYoung.HorizontalVolume
import LedrappierYoung.AdaptedLog
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Volume growth under summable distortion

The Hausdorff measure of an iterated horizontal image admits a lower
bound in terms of the sum of log determinants. The total loss is
bounded independently of the length of the orbit.
-/

open MeasureTheory Metric Set

namespace LedrappierYoung

local notation "S(" m ")" => EuclideanSpace ℝ (Fin m)

variable {m : ℕ} {ι : Type}

/-- The identity parametrization of an open ball has positive volume. -/
theorem range_volume_pos_of_ball {r : ℝ} {u : ball (0 : S(m)) r → S(m)}
    (hr : 0 < r) (h : ∀ s, u s = (s : S(m))) :
    0 < μH[(m : ℝ)] (range u) := by
  have hp : 0 < μH[Module.finrank ℝ S(m)] (ball (0 : S(m)) r) :=
    isOpen_ball.measure_pos _ ⟨0, mem_ball_self hr⟩
  rw [finrank_euclideanSpace_fin] at hp
  exact hp.trans_le (measure_mono fun s hs => ⟨⟨s, hs⟩, h ⟨s, hs⟩⟩)

/-- A summable relative error gives a uniform additive loss on the
logarithmic scale, assuming only positivity of the initial volume. -/
theorem iterated_volume {u : ℕ → ι → S(m)} {A : ℕ → S(m) ≃L[ℝ] S(m)} {e : ℕ → ℝ}
    (he : ∀ n, 0 ≤ e n) (he' : ∀ n, e n ≤ 1 / 2)
    (h : ∀ n s t, ‖(A n).symm (u (n + 1) s - u (n + 1) t) - (u n s - u n t)‖ ≤
      e n * dist (u n s) (u n t))
    (hs : Summable e) (hp : 0 < μH[(m : ℝ)] (range (u 0))) :
    ∃ C : ℝ, ∀ n : ℕ, evol ((∑ j ∈ Finset.range n, blockLog (A j)) - C) ≤
      μH[(m : ℝ)] (range (u n)) := by
  obtain ⟨r, _, hr, hr'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hp
  have hvol (n : ℕ) :
      evol ((∑ j ∈ Finset.range n, blockLog (A j)) -
        2 * (m : ℝ) * (∑ j ∈ Finset.range n, e j) + Real.log r) ≤
      μH[(m : ℝ)] (range (u n)) := by
    induction n with
    | zero =>
      simpa only [Finset.range_zero, Finset.sum_empty, mul_zero, sub_zero, zero_add,
        evol, Real.exp_log (ENNReal.ofReal_pos.mp hr)] using hr'.le
    | succ n ih =>
      have hstep := horizontal_volume (A := A n) (he n) (he' n) (h n)
      refine le_trans ?_ ((mul_le_mul_of_nonneg_left ih bot_le).trans hstep)
      rw [evol_mul, Finset.sum_range_succ, Finset.sum_range_succ]
      unfold blockLog
      exact le_of_eq (congrArg evol (by ring))
  refine ⟨2 * (m : ℝ) * (∑' j, e j) - Real.log r, fun n => ?_⟩
  refine (evol_mono ?_).trans (hvol n)
  have hsum := hs.sum_le_tsum (Finset.range n) (fun j _ => he j)
  linarith only [mul_le_mul_of_nonneg_left hsum
    (mul_nonneg (zero_le_two : (0 : ℝ) ≤ 2) (Nat.cast_nonneg m))]

end LedrappierYoung
