import LedrappierYoung.TubeGraph
import Pesin.Parametrization

/-!
# Lifting a differentiable fast graph to the original space

The graph theorem in Pesin solves the orbit equations in coordinates.
Lifting its orbits gives one parametrization with both the differential
conclusion in the initial chart and metric estimates at every time.
-/

open MeasureTheory Metric Set Filter

namespace LedrappierYoung.MovingChart.Atlas

variable {X S W U : Type} [MetricSpace X]
    [NormedAddCommGroup S] [NormedAddCommGroup W] [NormedAddCommGroup U]
    [NormedSpace ℝ S] [NormedSpace ℝ W] [NormedSpace ℝ U]
    [MeasurableSpace X] [MeasurableSpace S] [MeasurableSpace W] [MeasurableSpace U]
    {G : MovingChart X S W U} {T : X ≃ X} {A : Set X} {coarse : X → X → Prop}
    {τ a b f g η M r κ R : ℝ} {C : X → ℝ} {x : X}
    [CompleteSpace S] [CompleteSpace W] [CompleteSpace U]
    [BorelSpace S] [BorelSpace W] [BorelSpace U] [SecondCountableTopology S]
    [SecondCountableTopology W] [SecondCountableTopology U]

set_option maxHeartbeats 500000 in
/-- In the initial chart the derivative of the physical parametrization is
the horizontal inclusion. The tracking estimate compares any two points. -/
theorem smooth_disk (H : G.Atlas T A coarse g η M C) (D : G.Estimates A τ a b g η r κ R)
    (hfg : f + η ≤ g) (hx : x ∈ A)
    (hd : ∀ n, ContDiffOn ℝ 1 (G.F x n) (ball (G.centre T x n) (scale (-g) n)))
    (hhor : ∀ n (s : S), (fderiv ℝ (G.F x n) (G.centre T x n) (s,0)).2 = 0) :
    ∃ j : S → X, j 0 = x ∧
      (∀ s, ‖s‖ ≤ 1 → ∀ t, ‖t‖ ≤ 1 → dist s t ≤ C x * dist (j s) (j t) ∧
        ∀ n : ℕ, dist (T.symm^[n] (j s)) (T.symm^[n] (j t)) ≤ M * scale (-f) n * dist s t) ∧
      (∀ y, G.Stays T g x y ↔ ∃ s, ‖s‖ ≤ 1 ∧ j s = y) ∧
      ContDiffOn ℝ 1 (fun s => G.read x 0 (j s)) (ball 0 1) ∧
      HasFDerivAt (fun s => G.read x 0 (j s)) (ContinuousLinearMap.inl ℝ S (W × U)) 0 := by
  have P : Pesin.WeightedChart (G.F x) (G.B x) (G.centre T x) g r κ R :=
    ⟨⟨D.weight.fast, D.weight.nonneg, D.weight.vertical⟩,
      H.mapped hx (H.native x hx), D.injective x hx,
      fun n => (D.step x hx n).inverse, H.step_inputs hx D⟩
  obtain ⟨h, _, hk, ht⟩ := P.fast_graph
    (fun n => (H.map_meas n).comp (measurable_const.prodMk measurable_id)) hd
  let p := Pesin.disk (G.centre T x 0) h
  have lift_s (s : S) (hs : ‖s‖ ≤ 1) :
      ∃ y, G.Stays T g x y ∧ G.path T x y = Pesin.path (G.F x) (p s) :=
    H.lift hx (u := Pesin.path (G.F x) (p s)) ((hk.graph s (h s)).mpr ⟨hs, rfl⟩)
      (fun _ => rfl)
  let : Nonempty X := ⟨x⟩
  choose! j hj he using lift_s
  have hread (s : S) (hs : ‖s‖ ≤ 1) : G.read x 0 (j s) = p s :=
    congrFun (he s hs) 0
  have eq : EqOn (fun s => G.read x 0 (j s)) p (ball 0 1) :=
    fun s hs => hread s (by simpa using (ball_subset_closedBall hs : s ∈ closedBall (0 : S) 1))
  refine ⟨j, H.unique D hx (hj 0 (by simp)) (H.self hx) ?_, ?_, ?_,
    hk.disk_regular.congr eq,
    (Pesin.FastGraph.disk_tangent (G.centre T x 0) (ht hhor)).hasFDerivAt.congr_of_eventuallyEq ?_⟩
  · rw [hread 0 (by simp), show p 0 = G.centre T x 0 from hk.disk_zero]
    rfl
  · intro s hs t ht'
    constructor
    · have hdist : dist (G.read x 0 (j s)) (G.read x 0 (j t)) = dist s t := by
        rw [hread s hs, hread t ht']
        exact hk.disk_dist hs ht'
      simpa only [hdist, scale, Nat.cast_zero, zero_mul, Real.exp_zero, mul_one] using
        H.read_bound x hx 0 (j s) ((hj s hs).1 0) (j t) ((hj t ht').1 0)
    · intro n
      have hm := zero_le_one.trans H.size
      have hd' : dist (G.path T x (j s) n) (G.path T x (j t) n) ≤ scale (-g) n * dist s t := by
        rw [he s hs, he t ht']
        exact hk.tracking s hs t ht' n
      refine (H.inverse_bound x hx n _ ((hj s hs).1 n) _ ((hj t ht').1 n)).trans
        ((mul_le_mul_of_nonneg_left hd' (mul_nonneg hm (scale_pos _ _).le)).trans ?_)
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ dist_nonneg
      rw [mul_assoc, scale, scale, scale, ← Real.exp_add, ← mul_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (by linarith only [hfg]) (Nat.cast_nonneg _))) hm
  · intro y
    constructor
    · intro hy
      let s := (G.read x 0 y).1 - (G.read x 0 x).1
      have h₁ : dist (G.read x 0 y) (G.read x 0 x) ≤ 1 := by
        simpa [path, centre, scale] using mem_closedBall.mp (hy.2 0)
      rw [Prod.dist_eq] at h₁
      have hs : ‖s‖ ≤ 1 := by unfold s; rw [← dist_eq_norm]; exact (le_max_left _ _).trans h₁
      refine ⟨s, hs, H.unique D hx (hj _ hs) hy ?_⟩
      rw [hread s hs]
      change (G.read x 0 x).1 + s = _
      unfold s
      abel
    · rintro ⟨s, hs, rfl⟩
      exact hj s hs
  · filter_upwards [ball_mem_nhds (0 : S) zero_lt_one] with s hs
    exact eq hs

end LedrappierYoung.MovingChart.Atlas
