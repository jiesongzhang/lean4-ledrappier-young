import LedrappierYoung.FastGraph

/-!
# Horizontal coordinates along a whole disk orbit

The mixed contraction estimate applies on every tail of the normalized
orbit. The first horizontal distance on that tail controls all later
distances. Thus the horizontal projection is isometric on every time
slice of the disk in the corresponding moving chart.
-/

open MeasureTheory Set

namespace LedrappierYoung.MovingChart.Atlas

private theorem tail_horizontal {S V : Type} [NormedAddCommGroup S] [NormedAddCommGroup V]
    {u w : ℕ → S × V} {q : ℝ} (hq : q < 1)
    (hu : ∀ n, ‖u n‖ ≤ 1) (hw : ∀ n, ‖w n‖ ≤ 1)
    (hstep : ∀ (n : ℕ) (d : ℝ), dist (u n) (w n) ≤ d → dist (u (n + 1)) (w (n + 1)) ≤ d →
      dist (u (n + 1)).1 (w (n + 1)).1 ≤ q * d ∧ dist (u n).2 (w n).2 ≤ q * d)
    (k : ℕ) : dist (u k) (w k) = dist (u k).1 (w k).1 := by
  let d := ⨆ m : ℕ, dist (u (k + m)) (w (k + m))
  have hb : BddAbove (range fun m : ℕ => dist (u (k + m)) (w (k + m))) := by
    refine ⟨2, forall_mem_range.mpr fun m => ?_⟩
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans ((add_le_add (hu (k + m)) (hw (k + m))).trans_eq (by norm_num))
  have hd (m : ℕ) : dist (u (k + m)) (w (k + m)) ≤ d := le_ciSup hb m
  have h (m : ℕ) := hstep (k + m) d (hd m) (hd (m + 1))
  have hm : d ≤ max (dist (u k).1 (w k).1) (q * d) := by
    apply ciSup_le
    intro m
    rw [Prod.dist_eq]
    cases m with
    | zero => exact max_le_max le_rfl (h 0).2
    | succ m => exact (max_le (h m).1 (h (m + 1)).2).trans (le_max_right _ _)
  have hbound : d ≤ dist (u k).1 (w k).1 := by
    by_contra! hlt
    exact (max_lt hlt (mul_lt_of_lt_one_left (dist_nonneg.trans_lt hlt) hq)).not_ge hm
  refine le_antisymm ((hd 0).trans hbound) ?_
  rw [Prod.dist_eq]
  exact le_max_left _ _

variable {X S W U : Type} [MetricSpace X]
    [NormedAddCommGroup S] [NormedAddCommGroup W] [NormedAddCommGroup U]
    [NormedSpace ℝ S] [NormedSpace ℝ W] [NormedSpace ℝ U]
    [MeasurableSpace X] [MeasurableSpace S] [MeasurableSpace W] [MeasurableSpace U]
    {G : MovingChart X S W U} {T : X ≃ X} {A : Set X} {coarse : X → X → Prop}
    {τ a b g η M r κ R : ℝ} {C : X → ℝ} {x y z : X}

variable (H : G.Atlas T A coarse g η M C) (D : G.Estimates A τ a b g η r κ R)
include H

private theorem path_offset (hx : x ∈ A) (hy : G.Stays T g x y) {u : ℕ → S × W × U}
    (hs : ∀ n, G.F x n (offset g n (G.centre T x n) (u n)) =
      offset g (n+1) (G.centre T x (n+1)) (u (n+1)))
    (he : G.read x 0 y = G.centre T x 0 + u 0) (n : ℕ) :
    G.path T x y n = offset g n (G.centre T x n) (u n) := by
  induction n with
  | zero =>
    change G.read x 0 y = _
    simpa only [offset, scale, Nat.cast_zero, zero_mul, Real.exp_zero, one_smul] using he
  | succ n ih => rw [← H.mapped hx hy.1 n, ih, hs]

include D

/-- The horizontal projection computes the full distance at every time.
The initial horizontal distance bounds the entire weighted path. -/
theorem path_dist (hx : x ∈ A) (hy : G.Stays T g x y) (hz : G.Stays T g x z) (n : ℕ) :
    dist (G.path T x y n) (G.path T x z n) ≤
      scale (-g) n * dist (G.read x 0 y).1 (G.read x 0 z).1 ∧
    dist (G.path T x y n) (G.path T x z n) =
      dist (G.path T x y n).1 (G.path T x z n).1 := by
  obtain ⟨u, hu, hu', h₀⟩ := H.normalize hx hy
  obtain ⟨w, hw, hw', h₁⟩ := H.normalize hx hz
  rw [H.path_offset hx hy hu' h₀ n, H.path_offset hx hz hw' h₁ n, offset_dist]
  constructor
  · rw [h₀, h₁, Prod.fst_add, Prod.fst_add, dist_add_left]
    exact mul_le_mul_of_nonneg_left (weighted_lipschitz D.weight (D.injective x hx)
      (fun m => (D.step _ hx m).inverse) (H.step_inputs hx D) hu hw hu' hw' n)
      (scale_pos _ _).le
  · have hq : max (Real.exp (g-r)) (κ + R * Real.exp (-g)) < 1 :=
      max_lt (Real.exp_lt_one_iff.mpr (sub_neg.mpr D.weight.fast)) D.weight.vertical
    have hdist : dist (u n) (w n) = dist (u n).1 (w n).1 := by
      refine tail_horizontal hq hu hw ?_ n
      intro m d hm hm'
      obtain ⟨hf, he⟩ := H.step_inputs hx D m _ (offset_mem g m (G.centre T x m) (hu m)) _
        (offset_mem g m (G.centre T x m) (hw m))
      have h := weightedUpdate_dist (z' := G.centre T x (m+1)) D.weight.nonneg
        (D.step _ hx m).inverse hm hm' hf he
      rw [(weightedUpdate_eq (D.injective _ hx m)).mpr (hu' m),
        (weightedUpdate_eq (D.injective _ hx m)).mpr (hw' m), Prod.dist_eq, max_le_iff] at h
      exact h
    rw [hdist, offset, offset, Prod.fst_add, Prod.fst_add, dist_add_left]
    change _ = dist (scale (-g) n • (u n).1) (scale (-g) n • (w n).1)
    rw [dist_smul₀, Real.norm_of_nonneg (scale_pos _ _).le]

variable [CompleteSpace S] [CompleteSpace W] [CompleteSpace U]
    [BorelSpace S] [BorelSpace W] [BorelSpace U] [SecondCountableTopology S]
    [SecondCountableTopology W] [SecondCountableTopology U]

/-- Parametrize a centered disk by its initial horizontal coordinate.
No differentiability of the chart maps is required. -/
theorem orbit_disk (hx : x ∈ A) (hzero : ∀ n, G.centre T x n = 0) :
    ∃ j : S → X, j 0 = x ∧
      (∀ s, ‖s‖ ≤ 1 → G.Stays T g x (j s)) ∧
      (∀ s, ‖s‖ ≤ 1 → (G.read x 0 (j s)).1 = s) ∧
      (∀ n s, ‖s‖ ≤ 1 → ‖G.path T x (j s) n‖ ≤ scale (-g) n * ‖s‖) ∧
      ∀ n s, ‖s‖ ≤ 1 → ∀ t, ‖t‖ ≤ 1 →
        dist (G.path T x (j s) n) (G.path T x (j t) n) =
          dist (G.path T x (j s) n).1 (G.path T x (j t) n).1 := by
  obtain ⟨_, _, hg⟩ := H.graph D
  let : Nonempty X := ⟨x⟩
  choose! j hj he using (hg x hx).1
  have hfst (s : S) (hs : ‖s‖ ≤ 1) : (G.read x 0 (j s)).1 = s := by
    rw [he _ hs, hzero 0, zero_add]
  have hx₀ : (G.read x 0 x).1 = 0 := congrArg Prod.fst (hzero 0)
  refine ⟨j, H.unique D hx (hj 0 (by simp)) (H.self hx)
    ((hfst 0 (by simp)).trans hx₀.symm), hj, hfst, ?_,
    fun n s hs t ht => (H.path_dist D hx (hj s hs) (hj t ht) n).2⟩
  intro n s hs
  have h := (H.path_dist D hx (hj s hs) (H.self hx) n).1
  have hxn : G.path T x x n = 0 := hzero n
  rwa [hxn, dist_zero_right, hfst s hs, hx₀, dist_zero_right] at h

end LedrappierYoung.MovingChart.Atlas
