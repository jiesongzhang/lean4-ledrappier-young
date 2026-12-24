import LedrappierYoung.FastGraph

/-!
# Fast disks in the original metric space

The projection of the graph onto its horizontal coordinate is isometric
in the maximum norm. Passing to the original metric gives both Lipschitz
bounds, including a lower bound even at the centre.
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

variable [NormedSpace ℝ S] [CompleteSpace S] [CompleteSpace W] [CompleteSpace U]
    [BorelSpace S] [BorelSpace W] [BorelSpace U] [SecondCountableTopology S]
    [SecondCountableTopology W] [SecondCountableTopology U]

namespace Atlas

/-- All initial coordinates in the unit ball lift to unique points
in the tube. The parametrization is bi-Lipschitz on the closed ball. -/
theorem disk (H : G.Atlas T A coarse g η M C) (D : G.Estimates A τ a b g η r κ R)
    (hfg : f + η ≤ g) (hx : x ∈ A) :
    ∃ j : S → X, j 0 = x ∧
      (∀ s, ‖s‖ ≤ 1 → ∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] (j s)) ≤ M * scale (-f) n) ∧
      (∀ s, ‖s‖ ≤ 1 → ∀ t, ‖t‖ ≤ 1 → dist s t ≤ C x * dist (j s) (j t) ∧
        dist (j s) (j t) ≤ M * dist s t) ∧
      (∀ y, G.Stays T g x y ↔ ∃ s, ‖s‖ ≤ 1 ∧ j s = y) := by
  obtain ⟨h, _, hh⟩ := H.graph D
  obtain ⟨lift, slope⟩ := hh x hx
  let : Nonempty X := ⟨x⟩
  choose! j hj he using lift
  have hfst (s) (hs : ‖s‖ ≤ 1) :
      (G.read x 0 (j s)).1 = (G.read x 0 x).1 + s := by
    rw [he _ hs]
    rfl
  have hslope : max (Real.exp (g-r)) (κ + R * Real.exp (-g)) ≤ 1 :=
    max_le (Real.exp_le_one_iff.mpr (sub_nonpos.mpr D.weight.fast.le)) D.weight.vertical.le
  refine ⟨j, H.unique D hx (hj 0 (by simp)) (H.self hx) ?_,
    fun s hs => H.fast_bound hx (hj s hs) hfg, ?_, ?_⟩
  · rw [hfst 0 (by simp), add_zero]
  · intro s hs t ht
    have hdist : dist (G.read x 0 (j s)) (G.read x 0 (j t)) = dist s t := by
      rw [he _ hs, he _ ht, dist_add_left, Prod.dist_eq, max_eq_left]
      exact (slope s t hs ht).trans (mul_le_of_le_one_left dist_nonneg hslope)
    obtain ⟨hu, hv⟩ : j s ∈ G.domain x 0 ∧ j t ∈ G.domain x 0 :=
      ⟨(hj s hs).1 0, (hj t ht).1 0⟩
    constructor
    · simpa only [hdist, scale, Nat.cast_zero, zero_mul, Real.exp_zero, mul_one]
        using H.read_bound x hx 0 _ hu _ hv
    · simpa only [hdist, scale, Nat.cast_zero, zero_mul, Real.exp_zero, mul_one]
        using H.inverse_bound x hx 0 _ hu _ hv
  · intro y
    constructor
    · intro hy
      let s := (G.read x 0 y).1 - (G.read x 0 x).1
      have h₁ : dist (G.read x 0 y) (G.read x 0 x) ≤ 1 := by
        simpa [path, centre, scale] using mem_closedBall.mp (hy.2 0)
      rw [Prod.dist_eq] at h₁
      have hs : ‖s‖ ≤ 1 := by unfold s; rw [← dist_eq_norm]; exact (le_max_left _ _).trans h₁
      refine ⟨s, hs, H.unique D hx (hj _ hs) hy ?_⟩
      rw [hfst _ hs]
      unfold s
      abel
    · rintro ⟨s, hs, rfl⟩
      exact hj s hs

end Atlas
end LedrappierYoung.MovingChart
