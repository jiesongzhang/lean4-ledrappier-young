import LedrappierYoung.ManifoldAtlas

/-!
# Smoothness and tangent maps in the selected atlas

Fix the selector at the centre. The coordinate map of the dynamics is C¹
at every point of the working ball. For a disk through the centre, its
coordinate derivative is its manifold derivative in the selected frame,
multiplied by the inverse chart scale.
-/

noncomputable section

open Set Filter Metric Bundle Manifold SmoothDynamics.Frame
open scoped Topology

namespace LedrappierYoung.Atlas

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," X ")" => (fun x : X => TangentSpace I(d) x)

variable {d : ℕ} {X : Type} [MetricSpace X] [MeasurableSpace X]
    [ChartedSpace V(d) X] [IsManifold I(d) 1 X] [RiemannianBundle TX(d,X)]
    {a : Choice d X} {O : X → Set X} {B c : ℝ} {f : X → X}

set_option maxHeartbeats 1200000 in
theorem model_smooth (P : MetricPatches a O B) (hf : ContMDiff I(d) I(d) 1 f)
    (hc : 0 < c) (hcover : ∀ x, closedBall (read a x x) (c * 3) ⊆
      read a x '' domain a O f x) (x : X) (v : V(d)) (hv : v ∈ closedBall 0 3) :
    ContDiffAt ℝ 1 (model a f c x) v := by
  have hw : read a x x + c • v ∈ closedBall (read a x x) (c * 3) := by
    rw [mem_closedBall, dist_self_add_left, norm_smul, Real.norm_of_nonneg hc.le]
    rw [mem_closedBall, dist_zero_right] at hv
    exact mul_le_mul_of_nonneg_left hv hc.le
  obtain ⟨y, hy, he⟩ := hcover x hw
  have hs : ContDiffAt ℝ 1 (step a f x) (read a x x + c • v) := by
    have h₁ : y ∈ (chartAt V(d) (a.pick x)).source := P.fits _ hy.1
    have h₂ : f y ∈ (chartAt V(d) (a.pick (f x))).source := P.fits _ hy.2
    rw [← he, read_eq a h₁]
    let e := chartAt V(d) (a.pick x)
    let t := chartAt V(d) (a.pick (f x))
    have ht : f (e.symm (e y)) ∈ t.source := by rw [e.left_inv h₁]; exact h₂
    have hin : ContMDiffAt I(d) I(d) 1 e.symm (e y) :=
      contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds (e.map_source h₁))
    have hout : ContMDiffAt I(d) I(d) 1 t ((f ∘ e.symm) (e y)) :=
      contMDiffOn_chart.contMDiffAt (t.open_source.mem_nhds ht)
    exact (hout.comp _ ((hf _).comp _ hin)).contDiffAt.congr_of_eventuallyEq
      (step_germ a hf.continuous (e.map_source h₁) ht)
  have hin : ContDiffAt ℝ 1 (fun w : V(d) => read a x x + c • w) v :=
    contDiffAt_const.add (contDiffAt_id.const_smul c)
  exact ((hs.comp v hin).sub (contDiffAt_const (c := step a f x (read a x x)))).const_smul c⁻¹

/-- Smoothness in the frozen coordinates gives smoothness in the manifold. -/
theorem point_smooth (a : Choice d X) (hc : 0 < c)
    {m : ℕ} (x : X) (j : V(m) → X) (u : V(m))
    (hu : j u ∈ (chartAt V(d) (a.pick x)).source) (hj : ContinuousAt j u)
    (hd : ContDiffAt ℝ 1 (fun s => point a c x (j s)) u) :
    ContMDiffAt I(m) I(d) 1 j u := by
  let e := chartAt V(d) (a.pick x)
  have hnear : ∀ᶠ s in 𝓝 u, j s ∈ e.source :=
    hj.preimage_mem_nhds (e.open_source.mem_nhds hu)
  have hread : (fun s => read a x (j s)) =ᶠ[𝓝 u] e ∘ j :=
    hnear.mono fun _ hs => read_eq a hs
  have hs : ContDiffAt ℝ 1 (e ∘ j) u := by
    have h := (contDiffAt_const (c := read a x x)).add (hd.const_smul c)
    apply h.congr_of_eventuallyEq
    filter_upwards [hread] with s hs
    rw [← hs, point, smul_inv_smul₀ hc.ne', add_sub_cancel]
  have hi : ContMDiffAt I(d) I(d) 1 e.symm ((e ∘ j) u) :=
    contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds (e.map_source hu))
  apply (hi.comp _ hs.contMDiffAt).congr_of_eventuallyEq
  exact hnear.mono fun _ h => (e.left_inv h).symm

/-- The derivative of a disk through the centre in the scaled coordinates. -/
theorem point_differential (a : Choice d X) (hc : 0 < c)
    {m : ℕ} (j : V(m) → X) (hj : ContinuousAt j 0)
    (hd : ContDiffAt ℝ 1 (fun s => point a c (j 0) (j s)) 0) :
    ContMDiffAt I(m) I(d) 1 j 0 ∧ ∀ s : V(m),
      fderiv ℝ (fun t => point a c (j 0) (j t)) 0 s =
        c⁻¹ • a.e (j 0) (mfderiv I(m) I(d) j 0 s) := by
  let e := chartAt V(d) (a.pick (j 0))
  have h₀ : j 0 ∈ e.source := center a _
  have hnear : ∀ᶠ s in 𝓝 0, j s ∈ e.source :=
    hj.preimage_mem_nhds (e.open_source.mem_nhds h₀)
  have hread : (fun s => read a (j 0) (j s)) =ᶠ[𝓝 0] e ∘ j :=
    hnear.mono fun _ hs => read_eq a hs
  have hm := point_smooth a hc (j 0) j 0 h₀ hj hd
  refine ⟨hm, fun s => ?_⟩
  have ht : MDifferentiableAt I(d) I(d) e (j 0) :=
    (mdifferentiable_chart _).mdifferentiableAt h₀
  have he := (ht.hasMFDerivAt.comp _ (hm.mdifferentiableAt one_ne_zero).hasMFDerivAt).hasFDerivAt
  have hp := ((he.congr_of_eventuallyEq hread).sub_const (read a (j 0) (j 0))).const_smul c⁻¹
  change _ = c⁻¹ • (a.e (j 0) : TangentSpace I(d) (j 0) →L[ℝ] V(d))
    (mfderiv I(m) I(d) j 0 s)
  unfold Choice.e
  rw [Trivialization.coe_continuousLinearEquivAt_eq',
    TangentBundle.continuousLinearMapAt_trivializationAt (center a (j 0))]
  exact congrArg (fun L : V(m) →L[ℝ] V(d) => L s) hp.fderiv

variable [CompactSpace X] [BorelSpace X] {T : X ≃ᵐ X} {α : ℝ}

/-- The usual ambient atlas with smooth dynamics on the chart balls and
an explicit rule to transfer tangent images back to the manifold. -/
theorem smooth_manifold_atlas (P : MetricPatches a O B) (hi : ContMDiff I(d) I(d) 1 T.symm)
    (hh : ChartHolder d T.symm α) :
    ∃ D p g B' M u, AmbientCharts T.toEquiv univ D p g B' ∧
      AmbientDerivative univ g (mat a a T.symm) M α ∧
      0 < u ∧ (∀ x, closedBall x u ⊆ D x) ∧
      (∀ x, ∀ v ∈ closedBall 0 3, ContDiffAt ℝ 1 (g x) v) ∧
      (∀ x, ∀ (m : ℕ) (j : V(m) → X) (s : V(m)), j s ∈ D x → ContinuousAt j s →
        ContDiffAt ℝ 1 (fun t => p x (j t)) s → ContMDiffAt I(m) I(d) 1 j s) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ (m : ℕ) (j : V(m) → X), ContinuousAt j 0 →
        ContDiffAt ℝ 1 (fun s => p (j 0) (j s)) 0 →
        ∀ s : V(m), fderiv ℝ (fun t => p (j 0) (j t)) 0 s =
          c • a.e (j 0) (mfderiv I(m) I(d) j 0 s) := by
  obtain ⟨c, M, hc, hcover, hd⟩ := regular_model P hi hh
  obtain ⟨L, hL⟩ := ambient P (T := T.toEquiv) T.symm.measurable hc hcover
  obtain ⟨u, hu, hball⟩ := collar P hi.continuous
  refine ⟨_, _, _, L, M, u, hL, hd, hu, hball, model_smooth P hi hc hcover,
    fun x _ j s hs => point_smooth a hc x j s (P.fits _ hs.1), c⁻¹, inv_pos.mpr hc,
    fun _ j hj hdj => (point_differential a hc j hj hdj).2⟩

end LedrappierYoung.Atlas
