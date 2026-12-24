import LedrappierYoung.BorelAtlas
import LedrappierYoung.AmbientCharts

/-!
# A common scale for moving coordinates

Use the source patch intersected with the inverse image of the next
patch. The next patch is chosen at the image of the centre and stays
fixed on this entire domain. Compact cores ensure uniform room in the
manifold metric even at a discontinuity of the selector.
-/

noncomputable section

open Set Filter Metric Bundle Manifold SmoothDynamics.Frame
open scoped Topology

namespace LedrappierYoung

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," X ")" => (fun x : X => TangentSpace I(d) x)

variable {d : ℕ} {X : Type} [MetricSpace X] [MeasurableSpace X]
    [ChartedSpace V(d) X] [IsManifold I(d) 1 X] [RiemannianBundle TX(d,X)]
    {a : Choice d X} {O : X → Set X} {B : ℝ} {f : X → X}

namespace Atlas

def domain (a : Choice d X) (O : X → Set X) (f : X → X) (x : X) : Set X :=
  O (a.pick x) ∩ f ⁻¹' O (a.pick (f x))

def point (a : Choice d X) (c : ℝ) (x y : X) : V(d) :=
  c⁻¹ • (read a x y - read a x x)

def model (a : Choice d X) (f : X → X) (c : ℝ) (x : X) (v : V(d)) : V(d) :=
  c⁻¹ • (step a f x (read a x x + c • v) - step a f x (read a x x))

theorem collar [CompactSpace X] (P : MetricPatches a O B) (hf : Continuous f) :
    ∃ u : ℝ, 0 < u ∧ ∀ x, closedBall x u ⊆ domain a O f x := by
  have loc (p : ↥a.s × ↥a.s) : ∃ u : ℝ, 0 < u ∧
      cthickening u (a.K p.1 ∩ f ⁻¹' a.K p.2) ⊆ O p.1 ∩ f ⁻¹' O p.2 :=
    ((a.cls _).isCompact.inter_right ((a.cls _).preimage hf)).exists_cthickening_subset_open
      ((P.opens _).inter ((P.opens _).preimage hf))
      (fun _ hx => ⟨P.core _ hx.1, P.core _ hx.2⟩)
  choose u hu h using loc
  obtain ⟨D, hD⟩ := Finite.bddAbove_range fun p => (u p)⁻¹
  refine ⟨(max 1 D)⁻¹, inv_pos.mpr (lt_max_of_lt_left zero_lt_one), fun x => ?_⟩
  let p : ↥a.s × ↥a.s := (⟨a.pick x, a.sel x⟩, ⟨a.pick (f x), a.sel (f x)⟩)
  have hx : x ∈ a.K p.1 ∩ f ⁻¹' a.K p.2 := ⟨a.hit x, a.hit (f x)⟩
  have hle := inv_le_of_inv_le₀ (hu p) ((hD (mem_range_self p)).trans (le_max_right 1 D))
  exact (closedBall_subset_closedBall hle).trans ((closedBall_subset_cthickening hx _).trans (h p))

variable {c : ℝ}

theorem model_point (P : MetricPatches a O B) (hc : 0 < c)
    (x : X) {y : X} (hy : y ∈ domain a O f x) :
    model a f c x (point a c x y) = point a c (f x) (f y) := by
  unfold model point
  rw [smul_inv_smul₀ hc.ne', add_sub_cancel, step_center]
  unfold step
  rw [write_read a (P.fits _ hy.1)]

theorem point_inj (P : MetricPatches a O B) (hc : 0 < c)
    {x y z : X} (hy : y ∈ O (a.pick x)) (hz : z ∈ O (a.pick x)) :
    point a c x y = point a c x z ↔ y = z := by
  refine ⟨fun he => ?_, by rintro rfl; rfl⟩
  have he' := congrArg (fun v : V(d) => read a x x + c • v) he
  simp only [point, smul_inv_smul₀ hc.ne', add_sub_cancel] at he'
  rw [← write_read a (P.fits _ hy), he', write_read a (P.fits _ hz)]

theorem point_bounds (P : MetricPatches a O B) (hc : 0 < c)
    {x y z : X} (hy : y ∈ O (a.pick x)) (hz : z ∈ O (a.pick x)) :
    dist (point a c x y) (point a c x z) ≤ (c⁻¹ * B) * dist y z ∧
    dist y z ≤ B * c * dist (point a c x y) (point a c x z) := by
  unfold point
  rw [dist_smul₀, Real.norm_of_nonneg (inv_pos.mpr hc).le, dist_sub_right,
    read_eq a (P.fits _ hy), read_eq a (P.fits _ hz), mul_assoc, mul_assoc,
    mul_inv_cancel_left₀ hc.ne']
  obtain ⟨h₁, h₂⟩ := P.bounds _ (a.sel x) _ hy _ hz
  exact ⟨mul_le_mul_of_nonneg_left h₁ (inv_pos.mpr hc).le, h₂⟩

variable [BorelSpace X]

theorem ambient (P : MetricPatches a O B) {T : X ≃ X} (hf : Measurable T.symm)
    (hc : 0 < c) (hcover : ∀ x, closedBall (read a x x) (c * 3) ⊆
      read a x '' domain a O T.symm x) :
    ∃ B', AmbientCharts T univ (domain a O T.symm) (point a c) (model a T.symm c) B' := by
  let D := max 1 (max (c⁻¹ * B) (B * c))
  have h₁ : c⁻¹ * B ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : B * c ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  have hm : Measurable fun x => read a x x :=
    (measurable_read a).comp (measurable_id.prodMk measurable_id)
  have hs := measurable_step a hf
  refine ⟨D, hf, ?_, ?_, le_max_left _ _, ?_, ?_, ?_, ?_, ?_⟩

  · exact (measurable_const (a := c⁻¹)).smul ((measurable_read a).sub (hm.comp measurable_fst))
  · exact (measurable_const (a := c⁻¹)).smul ((hs.comp (measurable_fst.prodMk
      ((hm.comp measurable_fst).add ((measurable_const (a := c)).smul measurable_snd)))).sub
      (hs.comp (measurable_fst.prodMk (hm.comp measurable_fst))))
  · intro x _
    exact ⟨⟨P.core _ (a.hit _), P.core _ (a.hit _)⟩, by simp [point]⟩
  · intro x _ v hv
    have hw : read a x x + c • v ∈ closedBall (read a x x) (c * 3) := by
      rw [mem_closedBall, dist_self_add_left, norm_smul, Real.norm_of_nonneg hc.le]
      rw [mem_closedBall, dist_zero_right] at hv
      exact mul_le_mul_of_nonneg_left hv hc.le
    obtain ⟨y, hy, he⟩ := hcover x hw
    exact ⟨y, hy, by rw [point, he, add_sub_cancel_left, inv_smul_smul₀ hc.ne']⟩
  · intro x _ y hy z hz
    rw [model_point P hc x hy]
    exact point_inj P hc hy.2 hz.1
  · intro x _ y hy z hz
    exact (point_bounds P hc hy.1 hz.1).1.trans (mul_le_mul_of_nonneg_right h₁ dist_nonneg)
  · intro x _ y hy z hz
    exact (point_bounds P hc hy.1 hz.1).2.trans (mul_le_mul_of_nonneg_right h₂ dist_nonneg)

end Atlas

end LedrappierYoung
