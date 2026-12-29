import LedrappierYoung.SmoothDisk
import LedrappierYoung.SmoothNormalization
import LedrappierYoung.SmoothAtlas
import LedrappierYoung.HorizontalRange
import LedrappierYoung.DerivativeSpectrum
import LedrappierYoung.InclusiveDisk

/-!
# Differentiable fast plaques in the manifold

The parameter space is the Euclidean model of the full fast sum. The
image is defined independently of any partition. It contains the germ
of every family tracking the centre at a common strictly faster rate.
-/

noncomputable section

open Metric Filter MeasureTheory ErgodicTheory Manifold Bundle Set SmoothDynamics.Frame
open scoped Topology Matrix.Norms.L2Operator

namespace LedrappierYoung

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," X ")" => (fun x : X => TangentSpace I(d) x)

/-- A parametrized plaque, including the tangent image at its centre.
The metric estimates concern all pairs on the closed unit ball. -/
structure SmoothPlaque {d m : ℕ} {X : Type} [MetricSpace X]
    [ChartedSpace V(d) X] [IsManifold I(d) 1 X]
    (T : X ≃ X) (W : ∀ x : X, Submodule ℝ (TangentSpace I(d) x))
    (x : X) (t : ℝ) (j : V(m) → X) : Prop where
  centre : j 0 = x
  regular : ContMDiffOn I(m) I(d) 1 j (ball 0 1)
  tangent : LinearMap.range (mfderiv I(m) I(d) j 0).toLinearMap = W (j 0)
  bounds : ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ s, ‖s‖ ≤ 1 → ∀ u, ‖u‖ ≤ 1 →
    dist s u ≤ C * dist (j s) (j u) ∧ ∀ n : ℕ,
    dist (T.symm^[n] (j s)) (T.symm^[n] (j u)) ≤ B * scale (-t) n * dist s u

private theorem continuous_of_disk_bound {S X : Type} [NormedAddCommGroup S] [MetricSpace X]
    {j : S → X} {B : ℝ} (hb : 0 < B)
    (h : ∀ s, ‖s‖ ≤ 1 → ∀ u, ‖u‖ ≤ 1 → dist (j s) (j u) ≤ B * dist s u)
    {s : S} (hs : s ∈ ball (0 : S) 1) : ContinuousAt j s := by
  have hLip : LipschitzOnWith ⟨B, hb.le⟩ j (closedBall 0 1) :=
    LipschitzOnWith.of_dist_le_mul fun a ha b hb' =>
      h a (by simpa using ha) b (by simpa using hb')
  exact hLip.continuousOn.continuousAt
    (mem_of_superset (isOpen_ball.mem_nhds hs) ball_subset_closedBall)

private theorem chart_bound_of_decay {C ρ θ g v d : ℝ} {n : ℕ}
    (hc : 0 < C) (hρ : C * ρ < 1) (hv : g + θ < v) (hd : d ≤ ρ * scale (-v) n) :
    C * scale θ n * d ≤ scale (-g) n := by
  refine (mul_le_mul_of_nonneg_left hd (mul_pos hc (scale_pos _ _)).le).trans ?_
  rw [mul_mul_mul_comm, scale, scale, ← Real.exp_add, ← mul_add]
  refine (mul_le_of_le_one_left (Real.exp_pos _).le hρ.le).trans ?_
  have hgap : θ + -v ≤ -g := by linarith only [hv]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg n))

variable {d k : ℕ} {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [ChartedSpace V(d) X] [IsManifold I(d) 1 X] [RiemannianBundle TX(d,X)]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X}
    {a : Choice d X} {O : X → Set X} {B : ℝ} {U : Set X} {lam : Fin k → ℝ}
    {E : Fin k → X → Submodule ℝ V(d)} {rank : Finset (Fin k) → ℕ}

namespace RegularSplitting

local notation "Mdl" I:max => EuclideanSpace ℝ (Fin (rank I))

set_option maxHeartbeats 1600000 in
/-- A measurable radius of the exponential tracking condition that
places the entire tracking set in the interior of the smooth plaque. -/
theorem smooth_disk_radius (R : RegularSplitting μ T (gen a T) U k lam E rank)
    (patch : MetricPatches a O B) (ht : Ergodic T μ)
    (hT : ContMDiff I(d) I(d) 1 T) (hiT : ContMDiff I(d) I(d) 1 T.symm)
    {α τ t v : ℝ} (hh : ChartHolder d T.symm α)
    (i : Fin k) (hslow : ∀ j > i, lam j < τ) (h₁ : max 0 τ < t) (h₂ : t < v) (h₃ : v < lam i) :
    ∃ ρ : X → ℝ, Measurable ρ ∧ ∀ᵐ x ∂μ, 0 < ρ x ∧ ∃ j : V(rank (Finset.Iic i)) → X,
      SmoothPlaque T.toEquiv (fun y => ⨆ l ∈ Finset.Iic i, tangentBand a y (E l y)) x t j ∧
      ∀ y, (∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] y) ≤ ρ x * scale (-v) n) →
        ∃ s, ‖s‖ < 1 ∧ j s = y := by
  obtain ⟨D, p, f, B', M, u, hP, hF, hu, hball, hsmooth, hchart, β, hβ, hframe⟩ :=
    Atlas.smooth_manifold_atlas patch hiT hh
  obtain ⟨K, hK⟩ := generator_bound a hT hiT
  rw [← inverse_generator a hT hiT] at hF
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hk, P, F⟩ :=
    R.ambient_data hT.continuous hiT.continuous hK hP hF hu hball
  have hb (x : X) (_ : x ∈ U) : closedBall x (min u 1) ⊆ D x :=
    (closedBall_subset_closedBall (min_le_left _ _)).trans (hball x)
  let I := Finset.Iic i
  let J : Finset (Fin k) := ∅
  let N := Finset.Ioi i
  obtain ⟨G, C, c, σ, b, ξ, χ, ν, a₁, a₂, η, g, k₀, δ, ε, θ, hi, hL, ⟨GS⟩, ⟨GW⟩, ⟨GV⟩,
    hf, hsl, hmargin, hg, hθ, hθη, hθg, hv, H, hder⟩ :=
    R.inclusive_preparation (le_max_left _ _) hk P F i hslow h₁ h₂ h₃
  have hreg (x) (hx : x ∈ U) (w : Mdl I × Mdl J × Mdl N) (hw : w ∈ closedBall 0 1) :
      ContDiffAt ℝ 1 (fun z => G (T.symm x) (f x (R.assembly I J N x z))) w := by
    have hm : R.assembly I J N x w ∈ closedBall 0 3 := by
      rw [mem_closedBall, dist_zero_right] at hw ⊢
      exact ((R.assembly I J N x).le_opNorm_of_le hw).trans (by rw [mul_one]; exact hL x hx)
    exact (G (T.symm x)).contDiff.contDiffAt.comp w
      ((hsmooth x _ hm).comp w (R.assembly I J N x).contDiff.contDiffAt)
  obtain ⟨Y, r, hY, _, hfull, hinv, hr, hp, hsmall, hbound, hlog, _, L, haL, hD, hdomain,
      hsubset, hnorm⟩ :=
    H.construct_smooth_domains hder ht.toMeasurePreserving
      (ht.toMeasurePreserving.symm T) R.set R.full R.inv GS GW GV hf
      hsl hmargin.band_pos hmargin.error_pos (half_lt_self hθ) hreg
  have hA := haL g hg
  have hE := MovingChart.Estimates.of_derivative hmargin hD
  obtain ⟨hmρ, hpρ, huρ, hjρ⟩ := metricRadius_bounds (ζ := 3 * θ / 2)
    P.size (lt_min hu zero_lt_one) hr hp hsmall (fun x => (hlog x).trans (by linarith))
  let cost (x : X) := 4 / r x ^ 2 * C x
  let ρ (x : X) := min (metricRadius (min u 1) B' r x) (1 / cost x / 2)
  have hm : Measurable ρ :=
    hmρ.min (((measurable_const (a := (1 : ℝ))).div hA.distortion_meas).div_const 2)
  refine ⟨ρ, hm, ?_⟩
  filter_upwards [hfull] with x hx
  obtain ⟨hfd, hhor, _, e, hread, he⟩ := hnorm x hx
  obtain ⟨j, hzero, hpair, hstay, hj, hdj⟩ :=
    (hA.increase hθη.le).smooth_disk hE hmargin.gain hx (hfd g hg) hhor
  have hcp : 0 < cost x := zero_lt_one.trans_le (hA.size.trans (hA.distortion x))
  have hρ : 0 < ρ x := lt_min (hpρ x) (half_pos (one_div_pos.mpr hcp))
  have hcost : cost x * ρ x < 1 :=
    (lt_div_iff₀' hcp).mp ((min_le_right _ _).trans_lt (half_lt_self (one_div_pos.mpr hcp)))
  have hBp := zero_lt_one.trans_le hA.size
  have hcont (s) (hs : s ∈ ball (0 : Mdl I) 1) : ContinuousAt j s := by
    refine continuous_of_disk_bound hBp ?_ hs
    intro v hv w hw
    simpa only [Function.iterate_zero_apply, scale, Nat.cast_zero, zero_mul,
      Real.exp_zero, mul_one] using (hpair v hv w hw).2 0
  have hpj (s) (hs : s ∈ ball (0 : Mdl I) 1) :
      ContDiffAt ℝ 1 (fun w => p x (j w)) s := by
    have hj' := hj.contDiffAt (isOpen_ball.mem_nhds hs)
    apply ((R.assembly I J N x).contDiff.contDiffAt.comp s
      (e.symm.contDiff.contDiffAt.comp s hj')).congr_of_eventuallyEq
    refine Eventually.of_forall fun w => ?_
    change p x (j w) = R.assembly I J N x (e.symm (L.read x 0 (j w)))
    rw [hread, e.symm_apply_apply]
    exact (hi x (hY hx) (p x (j w))).symm
  refine ⟨hρ, j, ⟨hzero, ?_, ?_, _, _, hBp, hcp, hpair⟩, ?_⟩
  · intro s hs
    have hs' : ‖s‖ ≤ 1 := by simpa using (ball_subset_closedBall hs : s ∈ closedBall (0 : Mdl I) 1)
    have hjs := (hstay (j s)).mpr ⟨s, hs', rfl⟩
    exact (hchart x _ j s (hsubset _ hx (hjs.1 0)) (hcont s hs) (hpj s hs)).contMDiffWithinAt
  · subst x
    have h0 : (0 : Mdl I) ∈ ball (0 : Mdl I) 1 := mem_ball_self zero_lt_one
    have hfr := hframe _ j (hcont _ h0) (hpj _ h0)
    apply R.horizontal_range I J N (hY hx) (hi _ (hY hx)) he hβ.ne' (mfderiv I(rank I) I(d) j 0)
    intro s
    have hcomp := e.toContinuousLinearMap.hasFDerivAt.comp (0 : Mdl I)
      ((G (j 0)).hasFDerivAt.comp _ ((hpj _ h0).differentiableAt one_ne_zero).hasFDerivAt)
    have heq := hcomp.congr_of_eventuallyEq
      (Eventually.of_forall (fun u => hread (j u)) :
        (fun u => L.read (j 0) 0 (j u)) =ᶠ[𝓝 0] e ∘ G (j 0) ∘ (fun w => p (j 0) (j w)))
    exact (congrArg (fun z : V(d) => e (G (j 0) z)) (hfr s).symm).trans
      (DFunLike.congr_fun (heq.unique hdj) s)
  · intro y hy
    have htrack : Recurrent.Tracks T.toEquiv (metricRadius (min u 1) B' r) x y := by
      intro n
      refine (hy n).trans (le_trans ?_ (radius_past (T := T.toEquiv) hpρ hjρ x n))
      exact mul_le_mul (min_le_left _ _) (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (neg_le_neg hv.le) (Nat.cast_nonneg n)))
        (scale_pos _ _).le (hpρ x).le
    have hfol := P.follows_of_tracks hb (min_le_right _ _) hY hinv hp hbound huρ hx htrack
    have hins : L.Inside T.toEquiv x y :=
      fun n => hdomain x hx n _ (hfol n).1 (hfol n).2
    have hst : L.Stays T.toEquiv g x y := by
      refine ⟨hins, fun n => mem_closedBall.mpr ?_⟩
      rw [dist_comm]
      exact (hA.read_bound _ hx n _ (hA.native _ hx n) _ (hins n)).trans
        (chart_bound_of_decay hcp hcost hθg (hy n))
    obtain ⟨s, hs, heq⟩ := (hstay y).mp hst
    refine ⟨s, ?_, heq⟩
    have hd := (hpair 0 (by simp) s hs).1
    rw [hzero, heq, dist_zero_left] at hd
    have hxy : dist x y ≤ ρ x := by simpa [scale] using hy 0
    exact hd.trans_lt ((mul_le_mul_of_nonneg_left hxy hcp.le).trans_lt hcost)

/-- A full-rank C¹ plaque for each gap in the positive spectrum. Only
the comparison family in the last clause is required to track at rate v. -/
theorem smooth_inclusive_disk (R : RegularSplitting μ T (gen a T) U k lam E rank)
    (patch : MetricPatches a O B) (ht : Ergodic T μ)
    (hT : ContMDiff I(d) I(d) 1 T) (hiT : ContMDiff I(d) I(d) 1 T.symm)
    {α τ t v : ℝ} (hh : ChartHolder d T.symm α)
    (i : Fin k) (hslow : ∀ j > i, lam j < τ) (h₁ : max 0 τ < t) (h₂ : t < v) (h₃ : v < lam i) :
    ∀ᵐ x ∂μ, ∃ j : V(rank (Finset.Iic i)) → X,
      SmoothPlaque T.toEquiv (fun y => ⨆ l ∈ Finset.Iic i, tangentBand a y (E l y)) x t j ∧
      ∀ D : ℝ, 0 < D → ∀ᶠ y in 𝓝 x,
        (∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] y) ≤ D * scale (-v) n) →
        ∃ s, ‖s‖ ≤ 1 ∧ j s = y := by
  obtain ⟨w, htw, hwv⟩ := exists_between h₂
  obtain ⟨ρ, _, hfull⟩ := R.smooth_disk_radius patch ht hT hiT hh i hslow h₁ htw (hwv.trans h₃)
  filter_upwards [hfull] with x hx
  obtain ⟨hr, j, hj, hcap⟩ := hx
  refine ⟨j, hj, fun D hD => ?_⟩
  have hgap : w + 0 < v := by rwa [add_zero]
  filter_upwards [near_chart_tube hiT.continuous (inv_pos.mpr hr) hD hgap x] with y hy h
  have hbound (n : ℕ) : dist (T.symm^[n] x) (T.symm^[n] y) ≤ ρ x * scale (-w) n := by
    apply (inv_mul_le_iff₀ hr).mp
    simpa only [scale, mul_zero, Real.exp_zero, mul_one] using hy h n
  obtain ⟨s, hs, heq⟩ := hcap y hbound
  exact ⟨s, hs.le, heq⟩

end RegularSplitting
end LedrappierYoung
