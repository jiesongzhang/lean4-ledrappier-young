import LedrappierYoung.TubeGraph

/-!
# Measurable local fast graphs

The centre and the prescribed initial displacement are the parameters
of one measurable fixed point problem. The graph is formed inside the
original space by lifting the solution in the moving charts.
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

variable (H : G.Atlas T A coarse g η M C) (D : G.Estimates A τ a b g η r κ R)
include H D

/-- Solve for every centre and every displacement in the unit ball.
The graph function gives vertical displacement from the centre. -/
theorem graph :
    ∃ h : X × S → W × U, Measurable h ∧ ∀ x ∈ A,
      (∀ s : S, ‖s‖ ≤ 1 → ∃ y, G.Stays T g x y ∧
        G.read x 0 y = G.centre T x 0 + (s, h (x, s))) ∧
      ∀ s t : S, ‖s‖ ≤ 1 → ‖t‖ ≤ 1 → dist (h (x, s)) (h (x, t)) ≤
        max (Real.exp (g-r)) (κ + R * Real.exp (-g)) * dist s t := by
  let V : Set (X × S) := A ×ˢ closedBall 0 1
  have hV : MeasurableSet V := H.patch.prod measurableSet_closedBall
  obtain ⟨w, hw, hw'⟩ := weighted_orbit (F := fun p : X × S => G.F p.1)
    (B := fun p => G.B p.1) (z := fun p => G.centre T p.1) hV D.weight
    (fun n => (H.centre_meas n).comp measurable_fst)
    (fun n _ hu => (H.map_meas n).comp (measurable_fst.prodMk hu))
    (fun n _ hu => (H.inverse_meas n).comp (measurable_fst.prodMk hu))
    (fun _ hp => H.mapped hp.1 (H.native _ hp.1)) (fun _ hp => D.injective _ hp.1)
    (fun _ hp n => (D.step _ hp.1 n).inverse) (fun _ hp => H.step_inputs hp.1 D)
    measurable_snd (fun p hp => by simpa using mem_closedBall.mp hp.2)
  let h : X × S → W × U := fun p => (w p 0).2
  refine ⟨h, (hw 0).snd, fun x hx => ?_⟩
  have lift_s (s : S) (hs : ‖s‖ ≤ 1) : ∃ y, G.Stays T g x y ∧
      G.read x 0 y = G.centre T x 0 + (s, h (x, s)) := by
    obtain ⟨hw₁, hw₂, hw₃, _⟩ := hw' (x, s) ⟨hx, mem_closedBall.mpr (by simpa using hs)⟩
    obtain ⟨y, hy, he⟩ := H.lift hx (u := fun n => offset g n (G.centre T x n) (w (x, s) n))
      (fun n => offset_mem _ _ _ (hw₁ n)) hw₃
    refine ⟨y, hy, ?_⟩
    change G.path T x y 0 = _
    rw [he]
    change (w (x, s) 0).1 = s at hw₂
    have hp : w (x, s) 0 = (s, h (x, s)) := Prod.ext hw₂ rfl
    simpa only [offset, scale, Nat.cast_zero, zero_mul, Real.exp_zero, one_smul] using
      congrArg (G.centre T x 0 + ·) hp
  refine ⟨lift_s, fun s t hs ht => ?_⟩
  obtain ⟨y, hy, he⟩ := lift_s _ hs
  obtain ⟨v, hv, hv'⟩ := lift_s _ ht
  have hdist := H.slope D hx hy hv
  rw [he, hv', Prod.snd_add, Prod.snd_add, Prod.fst_add, Prod.fst_add,
    dist_add_left, dist_add_left] at hdist
  exact hdist

/-- The fast graph crosses the zero horizontal section exactly once
in the tube. The middle coordinate of the intersection, rescaled into
the unit ball, is a measurable function of the centre. -/
theorem section_coordinate :
    ∃ π : X → W, Measurable π ∧ (∀ x, ‖π x‖ ≤ 1) ∧ ∀ x ∈ A,
      ∃! u, G.Stays T g x u ∧ (G.read x 0 u).1 = 0 ∧
        π x = (1/2 : ℝ) • (G.read x 0 u).2.1 := by
  obtain ⟨h, hm, hg⟩ := H.graph D
  let s (x) := -(G.centre T x 0).1
  let p (x) := (1/2 : ℝ) • ((G.centre T x 0).2.1 + (h (x, s x)).1)
  have hs : Measurable s := (H.centre_meas 0).fst.neg
  have hp : Measurable p := (measurable_const (a := (1/2 : ℝ))).smul
    ((H.centre_meas 0).snd.fst.add (hm.comp (measurable_id.prodMk hs)).fst)
  have hit (x) (hx : x ∈ A) : ∃ u, G.Stays T g x u ∧ (G.read x 0 u).1 = 0 ∧
      A.indicator p x = (1/2 : ℝ) • (G.read x 0 u).2.1 := by
    obtain ⟨u, hu, he⟩ := (hg x hx).1 (s x)
      (by unfold s; rw [norm_neg]; exact (norm_fst_le _).trans (H.start x hx))
    refine ⟨u, hu, ?_, ?_⟩
    · rw [he, Prod.fst_add]
      exact add_neg_cancel _
    · rw [indicator_of_mem hx, he]
      rfl
  refine ⟨A.indicator p, hp.indicator H.patch, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ A
    · obtain ⟨u, hu, _, he⟩ := hit x hx
      have hdist : dist (G.read x 0 u) (G.centre T x 0) ≤ 1 := by
        have hh := mem_closedBall.mp (hu.2 0)
        simpa [path, scale] using hh
      have hb : ‖(G.read x 0 u).2.1‖ ≤ 2 :=
        calc
          _ ≤ ‖G.read x 0 u‖ := (norm_fst_le _).trans (norm_snd_le _)
          _ ≤ 2 := by
            rw [dist_eq_norm] at hdist
            have ht := norm_le_norm_sub_add (G.read x 0 u) (G.centre T x 0)
            linarith only [ht, H.start x hx, hdist]
      rw [he, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
      linarith
    simp [hx]
  · intro x hx
    obtain ⟨u, hu, hz, he⟩ := hit x hx
    exact ⟨u, ⟨hu, hz, he⟩, fun v hv => H.unique D hx hv.1 hu (hv.2.1.trans hz.symm)⟩

end Atlas
end LedrappierYoung.MovingChart
