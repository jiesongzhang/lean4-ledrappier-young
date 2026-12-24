import SmoothDynamics.Frame
import LedrappierYoung.RiemannianChart

/-!
# A finite choice of simultaneously controlled tangent and metric charts

Each compact core lies inside a patch on which both metric estimates hold.
The selection argument adapts SmoothDynamics.Frame.choose, copyright
(c) 2026 Smooth Dynamics contributors, Apache 2.0.
-/

open Bundle Manifold Filter Set SmoothDynamics.Frame
open scoped Topology

namespace LedrappierYoung

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "T(" d "," X ")" => (fun x : X ↦ TangentSpace I(d) x)

/-- The chosen frame uses charts with room around each core and a common
bound on distances for all selected patches. -/
structure MetricPatches {d : ℕ} {X : Type} [MetricSpace X] [MeasurableSpace X]
    [ChartedSpace E(d) X] [IsManifold I(d) 1 X]
    [RiemannianBundle T(d,X)]
    (a : Choice d X) (O : X → Set X) (B : ℝ) : Prop where
  opens : ∀ i, IsOpen (O i)
  fits : ∀ i, O i ⊆ (chartAt E(d) i).source
  core : ∀ i, a.K i ⊆ O i
  size : 0 < B
  bounds : ∀ i ∈ a.s, ∀ x ∈ O i, ∀ y ∈ O i,
    dist (chartAt E(d) i x) (chartAt E(d) i y) ≤ B * dist x y ∧
    dist x y ≤ B * dist (chartAt E(d) i x) (chartAt E(d) i y)

variable {d : ℕ} {X : Type} [MetricSpace X] [MeasurableSpace X]
    [ChartedSpace E(d) X] [IsManifold I(d) 1 X] [RiemannianBundle T(d,X)]
    [BorelSpace X] [CompactSpace X]
    [IsContinuousRiemannianBundle E(d) T(d,X)]
    [IsRiemannianManifold I(d) X]

/-- Coordinate charts and the frames used for the derivative cocycle can
share one Borel selector. The estimates are uniform over all its values. -/
theorem choose_metric_patches : ∃ (a : Choice d X) (O : X → Set X) (B : ℝ), MetricPatches a O B := by
  classical
  choose S hs hsource L _ hl using fun i : X => riemannian_chart (d := d) i
  let O := fun i => interior (S i)
  let t := trivializationAt E(d) T(d,X)
  have loc (i : X) : ∃ K ∈ 𝓝 i, IsClosed K ∧ K ⊆ O i ∧ K ⊆ (t i).baseSet ∧ ∃ C : ℝ,
      ∀ x ∈ K, ‖(t i).continuousLinearMapAt ℝ x‖ ≤ C ∧ ‖(t i).symmL ℝ x‖ ≤ C := by
    obtain ⟨A, _, hA⟩ := eventually_norm_trivializationAt_lt E(d) T(d,X) i
    obtain ⟨D, _, hD⟩ := eventually_norm_symmL_trivializationAt_lt E(d) T(d,X) i
    have hb : (t i).baseSet ∈ 𝓝 i :=
      (t i).open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' i)
    have ho : O i ∈ 𝓝 i := interior_mem_nhds.mpr (hs i)
    obtain ⟨K, hK, hKc, hKs⟩ :=
      exists_mem_nhds_isClosed_subset (inter_mem ho (inter_mem hb (inter_mem hA hD)))
    refine ⟨K, hK, hKc, fun _ hx => (hKs hx).1, fun _ hx => (hKs hx).2.1, max A D,
      fun _ hx => ?_⟩
    exact ⟨(hKs hx).2.2.1.le.trans (le_max_left _ _),
      (hKs hx).2.2.2.le.trans (le_max_right _ _)⟩
  choose K hK cls core fits C hb using loc
  have cov : univ ⊆ ⋃ i, interior (K i) :=
    fun x _ => mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (hK x)⟩
  obtain ⟨s, cover⟩ := isCompact_univ.elim_finite_subcover _ (fun _ => isOpen_interior) cov
  obtain ⟨pick, hp, hsel⟩ :=
    selector s (fun i => interior (K i)) (fun _ => isOpen_interior.measurableSet)
  have sel (x : X) := hsel x (cover (mem_univ _))
  have hit (x : X) : x ∈ K (pick x) := interior_subset (sel x).2
  obtain ⟨A, hA⟩ := (s.finite_toSet.image C).bddAbove
  obtain ⟨B, hB⟩ := (s.finite_toSet.image L).bddAbove
  refine ⟨⟨s, K, cls, pick, hp, fun x => (sel x).1, hit, fits,
    max 1 A, zero_lt_one.trans_le (le_max_left _ _), ?_⟩, O, max 1 B,
    fun _ => isOpen_interior, fun i => interior_subset.trans (hsource i), core,
    zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  · intro x
    have hx : C (pick x) ≤ max 1 A :=
      le_trans (hA (mem_image_of_mem _ (sel x).1)) (le_max_right _ _)
    exact ⟨(hb _ x (hit x)).1.trans hx, (hb _ x (hit x)).2.trans hx⟩
  · intro i hi x hx y hy
    have hi' : L i ≤ max 1 B := le_trans (hB (mem_image_of_mem _ hi)) (le_max_right _ _)
    obtain ⟨hu, hv⟩ := hl i x (interior_subset hx) y (interior_subset hy)
    exact ⟨hu.trans (mul_le_mul_of_nonneg_right hi' dist_nonneg),
      hv.trans (mul_le_mul_of_nonneg_right hi' dist_nonneg)⟩

end LedrappierYoung
