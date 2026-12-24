import LedrappierYoung.ChartOrbits
import LedrappierYoung.GraphLipschitz

/-!
# Uniqueness and slope in a shrinking tube

Every physical orbit staying in the tube has bounded rescaled
displacements solving the mixed equations. Its initial fast coordinate
determines the orbit. This comparison needs no measurable selection.
-/

open MeasureTheory Metric Set SmoothDynamics.FastLeaves

namespace LedrappierYoung.MovingChart

variable {X S W U : Type} [MetricSpace X]
    [NormedAddCommGroup S] [NormedAddCommGroup W] [NormedAddCommGroup U]
    [NormedSpace ℝ W] [NormedSpace ℝ U]
    [MeasurableSpace X] [MeasurableSpace S] [MeasurableSpace W] [MeasurableSpace U]
    {G : MovingChart X S W U} {T : X ≃ X} {A : Set X} {coarse : X → X → Prop}
    {τ a b f g η M r κ R : ℝ} {C : X → ℝ} {x y : X}

local notation "E" => S × W × U

variable [NormedSpace ℝ S]

namespace Atlas

variable (H : G.Atlas T A coarse g η M C) (D : G.Estimates A τ a b g η r κ R)
include H

theorem normalize (hx : x ∈ A) (hy : G.Stays T g x y) :
    ∃ u : ℕ → E, (∀ n, ‖u n‖ ≤ 1) ∧
      (∀ n, G.F x n (offset g n (G.centre T x n) (u n)) =
        offset g (n+1) (G.centre T x (n+1)) (u (n+1))) ∧
      G.read x 0 y = G.centre T x 0 + u 0 := by
  let u (n : ℕ) := scale g n • (G.path T x y n - G.centre T x n)
  have he (n) : offset g n (G.centre T x n) (u n) = G.path T x y n := by
    unfold offset u
    rw [smul_smul, scale, scale, ← Real.exp_add, mul_neg, neg_add_cancel,
      Real.exp_zero, one_smul, add_sub_cancel]
  refine ⟨u, fun n => ?_, fun n => ?_, ?_⟩
  · have h : dist (G.path T x y n) (G.centre T x n) ≤ scale (-g) n :=
      mem_closedBall.mp (hy.2 n)
    rw [← he, offset, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (scale_pos _ _).le] at h
    exact (mul_le_mul_iff_right₀ (scale_pos (-g) n)).mp (by rwa [mul_one])
  · rw [he, he]
    exact H.mapped hx hy.1 n
  · change G.path T x y 0 = _
    simpa only [offset, scale, Nat.cast_zero, zero_mul, Real.exp_zero, one_smul]
      using (he 0).symm

include D

theorem slope (hx : x ∈ A) {v : X} (hy : G.Stays T g x y) (hv : G.Stays T g x v) :
    dist (G.read x 0 y).2 (G.read x 0 v).2 ≤
      max (Real.exp (g-r)) (κ + R * Real.exp (-g)) *
        dist (G.read x 0 y).1 (G.read x 0 v).1 := by
  obtain ⟨u, hu, hu', h₀⟩ := H.normalize hx hy
  obtain ⟨w, hw, hw', h₁⟩ := H.normalize hx hv
  rw [h₀, h₁, Prod.snd_add, Prod.snd_add, Prod.fst_add, Prod.fst_add,
    dist_add_left, dist_add_left]
  exact weighted_vertical D.weight (D.injective x hx) (fun n => (D.step _ hx n).inverse)
    (H.step_inputs hx D) hu hw hu' hw' 0

theorem unique (hx : x ∈ A) {v : X} (hy : G.Stays T g x y) (hv : G.Stays T g x v)
    (he : (G.read x 0 y).1 = (G.read x 0 v).1) : y = v := by
  have h := H.slope D hx hy hv
  rw [he, dist_self, mul_zero] at h
  have he' : G.read x 0 y = G.read x 0 v := Prod.ext he (dist_le_zero.mp h)
  have h' := H.inverse_bound x hx 0 y (hy.1 0) v (hv.1 0)
  rw [he', dist_self, mul_zero] at h'
  exact dist_le_zero.mp h'

end Atlas
end LedrappierYoung.MovingChart
