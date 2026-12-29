import LedrappierYoung.GapLeaf

/-!
# The intrinsic local topology of a strong leaf

At a regular centre every full-rank plaque with the prescribed tangent
space and a rate inside the gap gives the same neighbourhood filter.
Its entire parameter ball lies in the strong leaf. The conclusions also
apply to independently chosen smooth plaques.
-/

noncomputable section

open Metric Filter MeasureTheory ErgodicTheory Manifold Bundle Set SmoothDynamics.Frame
open InvariantGraphs SmoothDynamics.FastLeaves
open scoped Topology Matrix.Norms.L2Operator

namespace LedrappierYoung

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," X ")" => (fun x : X => TangentSpace I(d) x)

variable {k : ℕ} {lam : Fin k → ℝ} {i : Fin k} {v t : ℝ}

theorem InGap.lower (h : InGap lam i v) : ∃ t, InGap lam i t ∧ t < v := by
  obtain ⟨_, _, τ, _, hband, hlow, hhigh⟩ :=
    slower_interval (i := i) (lam := lam) (τ := v) h.2.2
  obtain ⟨t, ht, htv⟩ := exists_between (max_lt h.1 hhigh)
  obtain ⟨ht₀, hτ⟩ := max_lt_iff.mp ht
  refine ⟨t, ⟨ht₀, htv.trans h.2.1, fun j hj => ?_⟩, htv⟩
  linarith only [hlow, hτ, (hband j (Finset.mem_Ioi.mpr hj)).2]

theorem InGap.min (h : InGap lam i v) (g : InGap lam i t) : InGap lam i (min v t) :=
  ⟨lt_min h.1 g.1, (min_le_left _ _).trans_lt h.2.1, fun j hj => lt_min (h.2.2 j hj) (g.2.2 j hj)⟩

variable {d : ℕ} {X : Type} [MetricSpace X] [ChartedSpace V(d) X] [IsManifold I(d) 1 X]
    {W : ∀ x : X, Submodule ℝ (TangentSpace I(d) x)} {x : X}

/-- A regular centre, with the same strong leaf throughout the gap and
a local capturing plaque for every cutoff in that gap. -/
structure LeafGeometry (T : X ≃ X) (lam : Fin k → ℝ) (i : Fin k)
    (W : ∀ x : X, Submodule ℝ (TangentSpace I(d) x)) (x : X) : Prop where
  gap : ∀ v, InGap lam i v → leaf T v x = strongLeaf T (lam i) x
  disk : ∀ v, InGap lam i v → ∃ t, InGap lam i t ∧ t < v ∧
    ∃ j : V(Module.finrank ℝ (W x)) → X, SmoothPlaque T W x t j ∧ CapturesAt T x v j

section
variable {T : X ≃ X} {m : ℕ} {j : V(m) → X}

theorem SmoothPlaque.tendsto_centre (hj : SmoothPlaque T W x t j) :
    Tendsto j (𝓝 0) (𝓝 x) := by
  have h0 : (0 : V(m)) ∈ ball (0 : V(m)) 1 := mem_ball_self zero_lt_one
  rw [← hj.centre]
  exact hj.regular.continuousOn.continuousAt (isOpen_ball.mem_nhds h0)

/-- The bi-Lipschitz lower bound brings all lifts of a nearby image
point in the closed unit disk into the specified parameter neighbourhood. -/
theorem SmoothPlaque.lift_near_centre (hj : SmoothPlaque T W x t j)
    {p : V(m) → Prop} (hp : ∀ᶠ u in 𝓝 (0 : V(m)), p u) :
    ∀ᶠ y in 𝓝 x, ∀ u, ‖u‖ ≤ 1 → j u = y → p u := by
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp hp
  obtain ⟨_, D, _, hD, hbound⟩ := hj.bounds
  filter_upwards [ball_mem_nhds x (div_pos hr hD)] with y hy u hu he
  have hd := (hbound u hu 0 (by simp)).1
  rw [hj.centre, he] at hd
  exact h (mem_ball.mpr (hd.trans_lt ((lt_div_iff₀' hD).mp (mem_ball.mp hy))))

theorem LeafGeometry.mem (G : LeafGeometry T lam i W x) (ht : InGap lam i t)
    (hj : SmoothPlaque T W x t j) {u : V(m)} (hu : ‖u‖ ≤ 1) :
    j u ∈ strongLeaf T (lam i) x := by
  obtain ⟨s, hs, hst⟩ := ht.lower
  obtain ⟨C, hC, h⟩ := hj.tracking
  rw [← G.gap s hs]
  refine mem_iff_exp_bound.mpr ⟨t, hst, C, hC.le, Eventually.of_forall fun n => ?_⟩
  rw [mul_comm (-t)]
  exact h u hu n

variable {f : V(Module.finrank ℝ (W x)) → X}

/-- Any plaque with the right dimension, tangent image and contraction
rate captures every uniformly tracking germ in the gap. -/
theorem LeafGeometry.captures (G : LeafGeometry T lam i W x) (ht : InGap lam i t)
    (hf : SmoothPlaque T W x t f) (hv : InGap lam i v) : CapturesAt T x v f := by
  obtain ⟨r, hr, hmin⟩ := (hv.min ht).lower
  obtain ⟨hrv, hrt⟩ := lt_min_iff.mp hmin
  obtain ⟨_, _, _, g, hg, hc⟩ := G.disk r hr
  have hlift := hg.lift_near_centre (hg.reverse_germ hf rfl (hg.faster_germ hc hf hrt))
  intro C hC
  filter_upwards [hc C hC, hlift] with y hy hy' h
  obtain ⟨u, hu, he⟩ := hy (fun n => (h n).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (neg_le_neg hrv.le) (Nat.cast_nonneg _))) hC.le))
  exact he ▸ hy' u hu he

/-- Inclusion of one leafwise neighbourhood is independent of which
smooth plaque is used to describe it. -/
theorem LeafGeometry.eventually (G : LeafGeometry T lam i W x) (ht : InGap lam i t)
    (hf : SmoothPlaque T W x t f) (hv : InGap lam i v) (hj : SmoothPlaque T W x v j)
    {p : X → Prop} (h : ∀ᶠ u in 𝓝 (0 : V(Module.finrank ℝ (W x))), p (f u)) :
    ∀ᶠ u in 𝓝 (0 : V(m)), p (j u) := by
  obtain ⟨r, hr, hrv⟩ := hv.lower
  have hg := hf.faster_germ (G.captures ht hf hr) hj hrv
  filter_upwards [hg, hj.tendsto_centre.eventually (hf.lift_near_centre h)] with u hu hu'
  obtain ⟨w, hw, he⟩ := hu
  exact he ▸ hu' w hw he

end

namespace RegularSplitting

variable [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [RiemannianBundle TX(d,X)]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X}
    {a : Choice d X} {O : X → Set X} {B : ℝ} {U : Set X}
    {E : Fin k → X → Submodule ℝ V(d)} {rank : Finset (Fin k) → ℕ}

theorem leaf_geometry (R : RegularSplitting μ T (gen a T) U k lam E rank)
    (P : MetricPatches a O B) (ht : Ergodic T μ)
    (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    {α : ℝ} (hh : ChartHolder d T.symm α) (i : Fin k) :
    ∀ᵐ x ∂μ, LeafGeometry T.toEquiv lam i (fun y => ⨆ l ∈ Finset.Iic i, tangentBand a y (E l y)) x := by
  have h (v : ℝ) (hv : InGap lam i v) : ∀ᵐ x ∂μ, ∃ t, InGap lam i t ∧ t < v ∧
      ∃ j : V(rank (Finset.Iic i)) → X,
        SmoothPlaque T.toEquiv (fun y => ⨆ l ∈ Finset.Iic i, tangentBand a y (E l y)) x t j ∧
        CapturesAt T.toEquiv x v j := by
    obtain ⟨t, htg, htv⟩ := hv.lower
    obtain ⟨τ, hτ, hτt⟩ := htg.lower
    exact (R.smooth_inclusive_disk P ht hf hi hh i hτ.2.2 (max_lt htg.1 hτt) htv hv.2.1).mono
      fun _ h' => ⟨t, htg, htv, h'⟩
  have hall := ae_all_iff.mpr fun r : {r : ℚ // InGap lam i r} => h r.val r.property
  filter_upwards [R.full, R.gap_leaf P ht hf hi hh i, hall] with x hx hg hd
  refine ⟨hg, fun v hv => ?_⟩
  obtain ⟨b, hb, hbv⟩ := hv.lower
  obtain ⟨r, hbr, hrv⟩ := exists_rat_btwn hbv
  have hr : InGap lam i r :=
    ⟨hb.1.trans hbr, hrv.trans hv.2.1, fun j hj => (hb.2.2 j hj).trans hbr⟩
  obtain ⟨t, ht', htr, j, hj, hc⟩ := hd ⟨r, hr⟩
  rw [R.tangent_rank x hx (Finset.Iic i)]
  refine ⟨t, ht', htr.trans hrv, j, hj, fun C hC => ?_⟩
  filter_upwards [hc C hC] with y hy h
  exact hy fun n => (h n).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (neg_le_neg hrv.le) (Nat.cast_nonneg _))) hC.le)

end RegularSplitting
end LedrappierYoung
