import LedrappierYoung.CrossStep
import SmoothDynamics.FastLeaves

/-!
# Backward contraction in moving charts

The fast component is controlled one step backward and the slow component
one step forward. The strict leaf cutoff rules out persistent slow growth.
The exponential losses allowed when comparing chart and ambient distances
are absorbed by the margins in the two component estimates.
-/

open Filter Metric Set SmoothDynamics.FastLeaves
open scoped Topology

namespace LedrappierYoung

variable {X : Type} [MetricSpace X]

/-- Two nonnegative components of a backward chord in moving charts.
The chart distortion may grow at rate `η`. The fast estimate gains this
rate over `r`, and the slow estimate leaves the same margin below `τ`. -/
def ChartDecay (T : X ≃ X) (x y : X) (τ r C : ℝ) : Prop :=
  0 < C ∧ τ < r ∧ ∃ (η : ℝ) (s u : ℕ → ℝ), 0 ≤ η ∧
    (∀ n, 0 ≤ s n) ∧ (∀ n, 0 ≤ u n) ∧ max (s 0) (u 0) ≤ C ∧
    (∀ n, dist (T.symm^[n] x) (T.symm^[n] y) ≤ scale η n * max (s n) (u n)) ∧
    (∀ n, max (s n) (u n) ≤ C * scale η n * dist (T.symm^[n] x) (T.symm^[n] y)) ∧
    (∀ n, s (n+1) ≤ Real.exp (-(r + η)) * max (s n) (u n)) ∧
    (∀ n, u n ≤ Real.exp (τ - η) * max (s (n+1)) (u (n+1)))

variable {T : X ≃ X} {x y : X} {τ r C : ℝ}

/-- A pair on the same fast leaf satisfies the ambient distance bound
at the stronger rate `r` for every backward iterate. -/
theorem ChartDecay.bound (H : ChartDecay T x y τ r C) (hy : y ∈ leaf T τ x) :
    ∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] y) ≤ C * scale (-r) n := by
  obtain ⟨_, hgap, η, s, u, hη, hs, hu, h0, hout, hin, hfast, hslow⟩ := H
  have ht := (weighted_dist_tendsto_zero hy).const_mul C
  rw [mul_zero] at ht
  have hlim : Tendsto (fun n => scale (τ - η) n * max (s n) (u n)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => mul_nonneg (scale_pos _ _).le
      ((hs n).trans (le_max_left _ _))) ?_ ht
    intro n
    refine (mul_le_mul_of_nonneg_left (hin n) (scale_pos (τ - η) n).le).trans_eq ?_
    rw [mul_assoc C, mul_left_comm, ← mul_assoc (scale (τ - η) n),
      scale, scale, ← Real.exp_add, show (n : ℝ) * (τ - η) + n * η = τ * n by ring]
  have hdecay := cross_decay (show τ - η < r + η by linarith) hs hu hfast hslow hlim
  intro n
  calc
    _ ≤ scale η n * max (s n) (u n) := hout n
    _ ≤ scale η n * (C * scale (-(r + η)) n) :=
      mul_le_mul_of_nonneg_left ((hdecay n).trans
        (mul_le_mul_of_nonneg_right h0 (scale_pos _ _).le)) (scale_pos _ _).le
    _ = _ := by
      rw [mul_left_comm, scale, scale, scale, ← Real.exp_add,
        show (n : ℝ) * η + n * -(r + η) = n * -r by ring]

/-- At a negative cutoff every pair in a compact space belongs to the
same fast leaf, so no separate leaf membership hypothesis is needed. -/
theorem ChartDecay.bound_of_negative [CompactSpace X] (H : ChartDecay T x y τ r C)
    (hτ : τ < 0) :
    ∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] y) ≤ C * scale (-r) n := by
  apply H.bound
  refine mem_iff_exp_bound.mpr ⟨0, hτ, diam (univ : Set X), diam_nonneg, ?_⟩
  refine Eventually.of_forall fun n => ?_
  rw [neg_zero, zero_mul, Real.exp_zero, mul_one]
  exact dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)

end LedrappierYoung
