import LedrappierYoung.SmoothAtom
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Hausdorff measure of smooth plaques

The two metric bounds on a plaque compare ambient Hausdorff measure
with Hausdorff measure in the parameter space, in the common dimension
of the plaque and its model. These comparisons hold on arbitrary
subsets of the closed parameter ball, including in dimension zero.
-/

open MeasureTheory Metric Set Manifold
open scoped ENNReal NNReal

namespace LedrappierYoung.SmoothPlaque

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))

variable {d m : ℕ} {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [ChartedSpace V(d) X] [IsManifold I(d) 1 X]
    {T : X ≃ X} {W : ∀ x : X, Submodule ℝ (TangentSpace I(d) x)}
    {t v r C : ℝ} {x : X} {j : V(m) → X}

/-- Uniform comparison in both directions for all parts of a plaque. -/
theorem hausdorff_image_bounds (H : SmoothPlaque T W x t j) :
    ∃ B C : ℝ≥0, ∀ S ⊆ closedBall (0 : V(m)) 1,
      μH[(m : ℝ)] (j '' S) ≤ (B : ℝ≥0∞) ^ m * μH[(m : ℝ)] S ∧
      μH[(m : ℝ)] S ≤ (C : ℝ≥0∞) ^ m * μH[(m : ℝ)] (j '' S) := by
  obtain ⟨B, D, hB, hD, hb⟩ := H.bounds
  refine ⟨⟨B, hB.le⟩, ⟨D, hD.le⟩, fun S hS => ?_⟩
  have hn (s : V(m)) (hs : s ∈ S) : ‖s‖ ≤ 1 := by simpa using hS hs
  have hu : LipschitzOnWith ⟨B, hB.le⟩ j S := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs u hu
    change dist (j s) (j u) ≤ B * dist s u
    simpa only [Function.iterate_zero_apply, scale, Nat.cast_zero, zero_mul,
      Real.exp_zero, mul_one] using (hb s (hn s hs) u (hn u hu)).2 0
  have hi : InjOn j S := by
    intro s hs u hu he
    have h := (hb s (hn s hs) u (hn u hu)).1
    rw [he, dist_self, mul_zero] at h
    exact dist_le_zero.mp h
  have hl : LipschitzOnWith ⟨D, hD.le⟩ (Function.invFunOn j S) (j '' S) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨s, hs, rfl⟩ _ ⟨u, hu, rfl⟩
    rw [hi.leftInvOn_invFunOn.eq hs, hi.leftInvOn_invFunOn.eq hu]
    exact (hb s (hn s hs) u (hn u hu)).1
  have h₁ := hu.hausdorffMeasure_image_le (Nat.cast_nonneg m)
  have h₂ := hl.hausdorffMeasure_image_le (Nat.cast_nonneg m)
  rw [ENNReal.rpow_natCast] at h₁
  rw [hi.leftInvOn_invFunOn.image_image, ENNReal.rpow_natCast] at h₂
  exact ⟨h₁, h₂⟩

/-- The parametrization preserves null sets in both directions. -/
theorem hausdorff_image_eq_zero_iff (H : SmoothPlaque T W x t j)
    {S : Set V(m)} (hS : S ⊆ closedBall 0 1) :
    μH[(m : ℝ)] (j '' S) = 0 ↔ μH[(m : ℝ)] S = 0 := by
  obtain ⟨_, _, h⟩ := H.hausdorff_image_bounds
  obtain ⟨h₁, h₂⟩ := h S hS
  constructor
  · intro hz
    rw [hz, mul_zero] at h₂
    exact nonpos_iff_eq_zero.mp h₂
  · intro hz
    rw [hz, mul_zero] at h₁
    exact nonpos_iff_eq_zero.mp h₁

/-- The whole closed plaque has finite measure in the model dimension. -/
theorem hausdorff_closedBall_ne_top (H : SmoothPlaque T W x t j) :
    μH[(m : ℝ)] (j '' closedBall 0 1) ≠ ∞ := by
  have hf : μH[Module.finrank ℝ V(m)] (closedBall (0 : V(m)) 1) < ∞ :=
    (isCompact_closedBall _ _).measure_lt_top
  rw [finrank_euclideanSpace_fin] at hf
  obtain ⟨B, _, h⟩ := H.hausdorff_image_bounds
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) hf.ne)
    (h _ Subset.rfl).1

/-- Each open parameter ball of positive radius inside the unit ball
has image of positive ambient measure in the model dimension. -/
theorem hausdorff_ball_pos (H : SmoothPlaque T W x t j) (hr : 0 < r) (hr' : r ≤ 1) :
    0 < μH[(m : ℝ)] (j '' ball 0 r) := by
  have hp : 0 < μH[Module.finrank ℝ V(m)] (ball (0 : V(m)) r) :=
    isOpen_ball.measure_pos _ ⟨0, mem_ball_self hr⟩
  rw [finrank_euclideanSpace_fin] at hp
  have hs : ball (0 : V(m)) r ⊆ closedBall 0 1 :=
    (ball_subset_ball hr').trans ball_subset_closedBall
  exact bot_lt_iff_ne_bot.mpr (mt (H.hausdorff_image_eq_zero_iff hs).mp hp.ne')

/-- A closed plaque has Hausdorff dimension equal to its parameter dimension. -/
theorem dimH_closedBall (H : SmoothPlaque T W x t j) :
    dimH (j '' closedBall 0 1) = (m : ℝ≥0∞) := by
  have hp := (H.hausdorff_ball_pos zero_lt_one le_rfl).trans_le
    (measure_mono (image_mono ball_subset_closedBall))
  rw [← ENNReal.coe_natCast]
  refine dimH_of_hausdorffMeasure_ne_zero_ne_top ?_ ?_ <;> rw [NNReal.coe_natCast]
  · exact hp.ne'
  · exact H.hausdorff_closedBall_ne_top

/-- The dimension is unchanged on every smaller open parameter ball. -/
theorem dimH_ball (H : SmoothPlaque T W x t j) (hr : 0 < r) (hr' : r ≤ 1) :
    dimH (j '' ball 0 r) = (m : ℝ≥0∞) := by
  have hs : ball (0 : V(m)) r ⊆ closedBall 0 1 :=
    (ball_subset_ball hr').trans ball_subset_closedBall
  rw [← ENNReal.coe_natCast]
  refine dimH_of_hausdorffMeasure_ne_zero_ne_top ?_ ?_ <;> rw [NNReal.coe_natCast]
  · exact (H.hausdorff_ball_pos hr hr').ne'
  · exact ne_top_of_le_ne_top H.hausdorff_closedBall_ne_top (measure_mono (image_mono hs))

/-- A faster tracking family with a fixed prefactor has finite
Hausdorff measure in some closed neighbourhood of its centre. -/
theorem hausdorff_tube_ne_top_of_const (H : SmoothPlaque T W x t j)
    (hc : CapturesAt T x v j) (hC : 0 < C) :
    ∃ r > (0 : ℝ), μH[(m : ℝ)] {y | dist x y ≤ r ∧ ∀ n : ℕ,
      dist (T.symm^[n] x) (T.symm^[n] y) ≤ C * scale (-v) n} ≠ ∞ := by
  obtain ⟨s, hs, hnear⟩ := Metric.mem_nhds_iff.mp (hc C hC)
  refine ⟨s / 2, half_pos hs, ne_top_of_le_ne_top H.hausdorff_closedBall_ne_top
    (measure_mono ?_)⟩
  intro y hy
  have hy' : y ∈ ball x s := by
    rw [mem_ball, dist_comm]
    exact hy.1.trans_lt (half_lt_self hs)
  obtain ⟨u, hu, he⟩ := hnear hy' hy.2
  exact ⟨u, by simpa using hu, he⟩

/-- The unit tracking tube has a finite local section. -/
theorem hausdorff_tube_ne_top (H : SmoothPlaque T W x t j) (hc : CapturesAt T x v j) :
    ∃ r > (0 : ℝ), μH[(m : ℝ)] {y | dist x y ≤ r ∧ ∀ n : ℕ,
      dist (T.symm^[n] x) (T.symm^[n] y) ≤ scale (-v) n} ≠ ∞ := by
  simpa only [one_mul] using H.hausdorff_tube_ne_top_of_const hc zero_lt_one

end LedrappierYoung.SmoothPlaque
