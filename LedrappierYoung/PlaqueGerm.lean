import LedrappierYoung.SmoothPlaque
import LedrappierYoung.CommonProjection
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Local uniqueness of full-rank smooth plaques

Project both plaques to a common tangent coordinate space. The two
projected maps give local coordinates by the inverse function theorem.
The metric lower bound on the outer plaque ensures that nearby points
of the inner plaque lift into the injectivity neighbourhood.
-/

noncomputable section

open Metric Filter Manifold Set
open scoped Topology

namespace LedrappierYoung.SmoothPlaque

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))

variable {m d : ℕ}

private theorem local_coordinates {f : V(m) → V(m)} {D : V(m) →L[ℝ] V(m)}
    (hf : HasStrictFDerivAt f D 0) (hD : D.IsInvertible) :
    (∃ U ∈ 𝓝 (0 : V(m)), InjOn f U) ∧ Filter.map f (𝓝 0) = 𝓝 (f 0) := by
  obtain ⟨e, rfl⟩ := hD
  let H := hf.toOpenPartialHomeomorph f
  exact ⟨⟨H.source, H.open_source.mem_nhds hf.mem_toOpenPartialHomeomorph_source, H.injOn⟩,
    hf.map_nhds_eq_of_equiv⟩

variable {X : Type} [MetricSpace X] [ChartedSpace V(d) X] [IsManifold I(d) 1 X]
    {T : X ≃ X} {W : ∀ x : X, Submodule ℝ (TangentSpace I(d) x)}
    {t s : ℝ} {x : X} {j k : V(m) → X}

set_option backward.isDefEq.respectTransparency false in
private theorem projected_derivative (hj : SmoothPlaque T W x t j) (P : V(d) →L[ℝ] V(m)) :
    HasStrictFDerivAt ((P ∘ extChartAt I(d) x) ∘ j)
      (P.comp (mfderiv I(m) I(d) j 0 : V(m) →L[ℝ] V(d))) 0 := by
  rw [← hj.centre]
  have hm := hj.regular.contMDiffAt (ball_mem_nhds (0 : V(m)) zero_lt_one)
  have hc : ContDiffAt ℝ 1 (extChartAt I(d) (j 0) ∘ j) 0 :=
    (contMDiffAt_iff_target.mp hm).2.contDiffAt
  have hd : HasFDerivAt (extChartAt I(d) (j 0) ∘ j)
      (mfderiv I(m) I(d) j 0 : V(m) →L[ℝ] V(d)) 0 := by
    have h := (hm.mdifferentiableAt one_ne_zero).hasMFDerivAt.2
    rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at h
    exact h
  exact (P.contDiff.contDiffAt.comp _ hc).hasStrictFDerivAt (P.comp_hasFDerivAt hd) one_ne_zero

private theorem lift_near (hj : SmoothPlaque T W x t j) (hk : SmoothPlaque T W x s k)
    (hsub : ∀ᶠ u in 𝓝 (0 : V(m)), ∃ v, ‖v‖ ≤ 1 ∧ j v = k u)
    {U : Set V(m)} (hU : U ∈ 𝓝 0) :
    ∀ᶠ u in 𝓝 (0 : V(m)), ‖u‖ ≤ 1 ∧ ∃ v ∈ U, j v = k u := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨_, C, _, _, hbound⟩ := hj.bounds
  have hcont := (hk.regular.contMDiffAt (ball_mem_nhds (0 : V(m)) zero_lt_one)).continuousAt
  have hc : ContinuousAt (fun u => C * dist (k u) (j 0)) 0 :=
    continuousAt_const.mul (hcont.dist continuousAt_const)
  have hsmall : ∀ᶠ u in 𝓝 (0 : V(m)), C * dist (k u) (j 0) < r :=
    hc.eventually (gt_mem_nhds (by simpa only [hk.centre, hj.centre, dist_self, mul_zero] using hr))
  filter_upwards [hsub, hsmall, ball_mem_nhds (0 : V(m)) zero_lt_one] with u hu hsmall' hu'
  obtain ⟨v, hv, he⟩ := hu
  have h := (hbound v hv 0 (by simp)).1
  rw [he] at h
  exact ⟨by simpa using (ball_subset_closedBall hu' : u ∈ closedBall (0 : V(m)) 1),
    v, hball (mem_ball.mpr (h.trans_lt hsmall')), he⟩

set_option backward.isDefEq.respectTransparency false in
/-- Two full-rank plaques through the same centre tangent to the same
space have equal image germs as soon as one germ contains the other. -/
theorem reverse_germ (hj : SmoothPlaque T W x t j) (hk : SmoothPlaque T W x s k)
    (hrank : Module.finrank ℝ (W x) = m)
    (hsub : ∀ᶠ u in 𝓝 (0 : V(m)), ∃ v, ‖v‖ ≤ 1 ∧ j v = k u) :
    ∀ᶠ v in 𝓝 (0 : V(m)), ∃ u, ‖u‖ ≤ 1 ∧ k u = j v := by
  let A : V(m) →L[ℝ] V(d) := mfderiv I(m) I(d) j 0
  let B : V(m) →L[ℝ] V(d) := mfderiv I(m) I(d) k 0
  let S : X → Submodule ℝ V(d) := fun y => W y
  have ha : LinearMap.range A.toLinearMap = S x := by
    rw [← hj.centre]
    exact hj.tangent
  have hb : LinearMap.range B.toLinearMap = S x := by
    rw [← hk.centre]
    exact hk.tangent
  obtain ⟨P, hP, hQ⟩ := common_projection A B (ha.trans hb.symm) (by rw [ha]; exact hrank)
  let π := P ∘ extChartAt I(d) x
  obtain ⟨⟨U, hU, hinj⟩, hjmap⟩ := local_coordinates (hj.projected_derivative P) hP
  have hkmap := (local_coordinates (hk.projected_derivative P) hQ).2
  have heq : Filter.map (π ∘ j) (𝓝 0) = Filter.map (π ∘ k) (𝓝 0) := by
    unfold π
    rw [hjmap, hkmap]
    simp only [Function.comp_apply, hj.centre, hk.centre]
  let D := {u : V(m) | ‖u‖ ≤ 1 ∧ ∃ v ∈ U, j v = k u}
  have hD : D ∈ 𝓝 0 := lift_near hj hk hsub hU
  have hnear : ∀ᶠ v in 𝓝 (0 : V(m)), (π ∘ j) v ∈ (π ∘ k) '' D := by
    change (π ∘ k) '' D ∈ Filter.map (π ∘ j) (𝓝 0)
    rw [heq]
    exact image_mem_map hD
  filter_upwards [hnear, hU] with v hv hvU
  obtain ⟨u, ⟨hu, w, hw, he⟩, huv⟩ := hv
  have hwv : w = v := hinj hw hvU (by
    change π (j w) = π (j v)
    rw [he]
    exact huv)
  exact ⟨u, hu, he.symm.trans (congrArg j hwv)⟩

end LedrappierYoung.SmoothPlaque
