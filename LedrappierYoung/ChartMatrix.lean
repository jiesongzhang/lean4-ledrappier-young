import SmoothDynamics.Frame

/-!
# Coordinate derivatives in the chosen tangent frame

The chart indices are frozen when differentiating, so no continuity of
the Borel selector is needed.
-/

open Bundle Manifold SmoothDynamics.Frame

namespace LedrappierYoung

variable {d : ℕ} {X : Type}

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))

variable [MetricSpace X] [ChartedSpace E(d) X]

/-- Smoothness of the representative of a map in two fixed charts. -/
theorem chart_smooth [IsManifold I(d) 2 X] {f : X → X} (hf : ContMDiff I(d) I(d) 2 f)
    (i j x : X) (hi : x ∈ (chartAt E(d) i).source) (hj : f x ∈ (chartAt E(d) j).source) :
    ContDiffAt ℝ 2 ((chartAt E(d) j) ∘ f ∘ (chartAt E(d) i).symm) (chartAt E(d) i x) := by
  have hs : ContMDiffAt I(d) I(d) 2 (chartAt E(d) i).symm (chartAt E(d) i x) :=
    contMDiffOn_chart_symm.contMDiffAt ((chartAt E(d) i).open_target.mem_nhds
      ((chartAt E(d) i).map_source hi))
  have ht : ContMDiffAt I(d) I(d) 2 (chartAt E(d) j)
      ((f ∘ (chartAt E(d) i).symm) (chartAt E(d) i x)) := by
    rw [Function.comp_apply, (chartAt E(d) i).left_inv hi]
    exact contMDiffOn_chart.contMDiffAt ((chartAt E(d) j).open_source.mem_nhds hj)
  exact (ht.comp _ ((hf _).comp _ hs)).contDiffAt

variable [MeasurableSpace X] [IsManifold I(d) 1 X]
    [RiemannianBundle (fun x : X => TangentSpace I(d) x)]

/-- The tangent matrix of a map agrees with the Fréchet derivative in
the charts selected at the source and target points. -/
theorem chart_matrix (a : Choice d X) {f : X → X} (hf : ContMDiff I(d) I(d) 1 f) (x : X) :
    HasFDerivAt (𝕜 := ℝ) ((chartAt E(d) (a.pick (f x))) ∘ f ∘ (chartAt E(d) (a.pick x)).symm)
      (mat a a f x) (chartAt E(d) (a.pick x) x) := by
  have hi : x ∈ (chartAt E(d) (a.pick x)).source := a.fits _ (a.hit _)
  have hj : f x ∈ (chartAt E(d) (a.pick (f x))).source := a.fits _ (a.hit _)
  have hs : MDifferentiableAt I(d) I(d) (chartAt E(d) (a.pick x)).symm
      (chartAt E(d) (a.pick x) x) :=
    (mdifferentiable_chart _).symm.mdifferentiableAt ((chartAt E(d) (a.pick x)).map_source hi)
  have ht : MDifferentiableAt I(d) I(d) (chartAt E(d) (a.pick (f x)))
      ((f ∘ (chartAt E(d) (a.pick x)).symm) (chartAt E(d) (a.pick x) x)) := by
    rw [Function.comp_apply, (chartAt E(d) (a.pick x)).left_inv hi]
    exact (mdifferentiable_chart _).mdifferentiableAt hj
  have h := (ht.hasMFDerivAt.comp _
    (((hf.mdifferentiable one_ne_zero) _).hasMFDerivAt.comp _ hs.hasMFDerivAt)).hasFDerivAt
  unfold mat Choice.e
  rw [Trivialization.coe_continuousLinearEquivAt_eq',
    Trivialization.symm_continuousLinearEquivAt_eq',
    TangentBundle.continuousLinearMapAt_trivializationAt hj,
    TangentBundle.symmL_trivializationAt hi, ModelWithCorners.range_eq_univ, mfderivWithin_univ]
  -- Evaluate the base points of the two outer derivatives.
  iterate 2 rw [Function.comp_apply, (chartAt E(d) (a.pick x)).left_inv hi] at h
  exact h

end LedrappierYoung
