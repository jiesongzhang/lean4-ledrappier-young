import LedrappierYoung.MovingChart

/-!
# Lifting orbits of local chart maps

The shrinking balls are covered individually by the charts. Compatibility
of a pair of chart points at consecutive times forces compatibility of
their preimages. This lifts the entire infinite orbit without a choice
of a chart inverse measurable in the centre.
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

def Stays (G : MovingChart X S W U) (T : X ≃ X) (g : ℝ) (x y : X) : Prop :=
  G.Inside T x y ∧ ∀ n, G.path T x y n ∈ G.tube T g x n

namespace Atlas

variable (H : G.Atlas T A coarse g η M C)
include H

theorem self (hx : x ∈ A) : G.Stays T g x x :=
  ⟨H.native _ hx, fun _ => mem_closedBall_self (scale_pos _ _).le⟩

theorem include_stay (hx : x ∈ A) (hy : y ∈ A) (h : coarse x y)
    {v : X} (hv : G.Stays T g y v) : G.Inside T x v :=
  fun n => H.overlap x hx y hy h n _ (hv.1 n) (hv.2 n)

theorem mapped (hx : x ∈ A) (hy : G.Inside T x y) (n : ℕ) :
    G.F x n (G.path T x y n) = G.path T x y (n+1) :=
  (H.transition x hx n _ (hy n) _ (hy (n+1))).mpr
    (Function.iterate_succ_apply' T.symm n y).symm

theorem lift (hx : x ∈ A) {u : ℕ → E} (hu : ∀ n, u n ∈ G.tube T g x n)
    (hs : ∀ n, G.F x n (u n) = u (n+1)) :
    ∃ y, G.Stays T g x y ∧ G.path T x y = u := by
  choose v hv he using fun n => H.covers _ hx n (hu n)
  have hiter (n : ℕ) : T.symm^[n] (v 0) = v n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      exact (H.transition _ hx n _ (hv n) _ (hv (n+1))).mp (by rw [he, he, hs])
  have hh : G.path T x (v 0) = u := funext fun n => by rw [path, hiter, he]
  refine ⟨v 0, ⟨fun n => ?_, ?_⟩, hh⟩
  · rw [hiter]
    exact hv n
  · rw [hh]
    exact hu

theorem fast_bound (hx : x ∈ A) (hy : G.Stays T g x y) (hfg : f + η ≤ g) (n : ℕ) :
    dist (T.symm^[n] x) (T.symm^[n] y) ≤ M * scale (-f) n := by
  have h : dist (G.centre T x n) (G.path T x y n) ≤ scale (-g) n :=
    (dist_comm _ _).trans_le (mem_closedBall.mp (hy.2 n))
  have hm := zero_le_one.trans H.size
  refine (H.inverse_bound _ hx n _ (H.native _ hx n) _ (hy.1 n)).trans
    ((mul_le_mul_of_nonneg_left h (mul_nonneg hm (scale_pos _ _).le)).trans ?_)
  rw [mul_assoc, scale, scale, scale, ← Real.exp_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (by linarith only [hfg]) (Nat.cast_nonneg _))) hm

theorem fast (hx : x ∈ A) (hy : G.Stays T g x y) (hfg : f + η ≤ g)
    (hτ : τ < f) : y ∈ leaf T τ x := by
  refine mem_iff_exp_bound.mpr ⟨f, hτ, M, zero_le_one.trans H.size, .of_forall fun n => ?_⟩
  rw [mul_comm (-f)]
  exact H.fast_bound hx hy hfg n

theorem step_inputs (hx : x ∈ A) (hs : G.Estimates A τ a b g η r κ R) (n : ℕ) :
    ∀ u ∈ G.tube T g x n, ∀ v ∈ G.tube T g x n,
      dist (G.F x n u).1 (G.F x n v).1 ≤ Real.exp (-r) * dist u v ∧
      dist (u.2 - G.B x n (G.F x n u).2) (v.2 - G.B x n (G.F x n v).2) ≤ κ * dist u v := by
  have inc := (H.covers x hx n).trans (H.image x hx n).image_subset
  exact fun u hu v hv => ⟨(hs.step x hx n).fast u (inc hu) v (inc hv),
    (hs.step x hx n).error u (inc hu) v (inc hv)⟩

end Atlas
end LedrappierYoung.MovingChart
