import LedrappierYoung.CompactDerivative
import LedrappierYoung.ChartMatrix
import LedrappierYoung.MetricPatches

/-!
# Uniform coordinate control across chart changes

On each fixed pair of patches we work on the compact set of possible
centres. The minimum radius over these pairs remains positive even when
the Borel selector is discontinuous.
-/

open Bundle Manifold Set Metric SmoothDynamics.Frame

namespace LedrappierYoung

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))

/-- Local Hölder regularity of the derivative in fixed source and target charts.
There is no uniform choice of neighbourhoods or constants in this hypothesis. -/
structure ChartHolder (d : ℕ) {X : Type} [MetricSpace X] [ChartedSpace E(d) X]
    (f : X → X) (α : ℝ) : Prop where
  pos : 0 < α
  local_estimate : ∀ i j x : X, x ∈ (chartAt E(d) i).source → f x ∈ (chartAt E(d) j).source →
    HolderDerivativeAt ((chartAt E(d) j) ∘ f ∘ (chartAt E(d) i).symm) α (chartAt E(d) i x)

variable {d : ℕ} {X : Type} [MetricSpace X] [ChartedSpace E(d) X]

theorem ChartHolder.of_contMDiff [IsManifold I(d) 2 X] {f : X → X}
    (hf : ContMDiff I(d) I(d) 2 f) : ChartHolder d f 1 :=
  ⟨zero_lt_one, fun i j x hi hj => .of_contDiffAt (chart_smooth hf i j x hi hj)⟩

variable [CompactSpace X] [MeasurableSpace X] [IsManifold I(d) 1 X]
    [RiemannianBundle (fun x : X ↦ TangentSpace I(d) x)]

theorem MetricPatches.pair_derivative {a : Choice d X} {O : X → Set X} {B α : ℝ}
    (P : MetricPatches a O B) {f : X → X} (hf : Continuous f) (hh : ChartHolder d f α) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ x : X, ∀ y ∈ closedBall (chartAt E(d) (a.pick x) x) r,
      let e := chartAt E(d) (a.pick x)
      let g := (chartAt E(d) (a.pick (f x))) ∘ f ∘ e.symm
      y ∈ e.target ∧ e.symm y ∈ O (a.pick x) ∧ f (e.symm y) ∈ O (a.pick (f x)) ∧
      DifferentiableAt ℝ g y ∧ ‖fderiv ℝ g y - fderiv ℝ g (e x)‖ ≤ C * dist y (e x) ^ α := by
  have loc (p : ↥a.s × ↥a.s) : ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ x ∈ a.K p.1 ∩ f ⁻¹' a.K p.2, ∀ y ∈ closedBall (chartAt E(d) p.1.val x) r,
        let e := chartAt E(d) p.1.val
        let g := (chartAt E(d) p.2.val) ∘ f ∘ e.symm
        y ∈ e.target ∧ e.symm y ∈ O p.1 ∧ f (e.symm y) ∈ O p.2 ∧
        DifferentiableAt ℝ g y ∧ ‖fderiv ℝ g y - fderiv ℝ g (e x)‖ ≤ C * dist y (e x) ^ α := by
    let e := chartAt E(d) p.1.val
    let K := a.K p.1 ∩ f ⁻¹' a.K p.2
    let g := (chartAt E(d) p.2.val) ∘ f ∘ e.symm
    have hfit : K ⊆ e.source := fun _ hx => a.fits _ hx.1
    have hc : IsCompact (e '' K) := ((a.cls _).isCompact.inter_right
      ((a.cls _).preimage hf)).image_of_continuousOn (e.continuousOn.mono hfit)
    have ho := e.isOpen_inter_preimage_symm
      ((P.opens p.1).inter ((P.opens p.2).preimage hf))
    have hsub : e '' K ⊆ e.target ∩ e.symm ⁻¹' (O p.1 ∩ f ⁻¹' O p.2) := by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨e.map_source (hfit hx), ?_⟩
      rw [mem_preimage, e.left_inv (hfit hx)]
      exact ⟨P.core _ hx.1, P.core _ hx.2⟩
    have hs : ∀ z ∈ e '' K, HolderDerivativeAt g α z := by
      rintro _ ⟨x, hx, rfl⟩
      exact hh.local_estimate _ _ _ (hfit hx) (a.fits _ hx.2)
    obtain ⟨r, C, hr, hC, h⟩ := compact_derivative hc ho hsub hs
    refine ⟨r, C, hr, hC, fun x hx y hy => ?_⟩
    obtain ⟨h1, h2⟩ := h _ (mem_image_of_mem _ hx) _ hy
    exact ⟨h1.1, h1.2.1, h1.2.2, h2⟩
  choose r C hr _ h using loc
  obtain ⟨D, hD⟩ := (Set.finite_range (fun p => max (r p)⁻¹ (C p))).bddAbove
  have hpos : 0 < max 1 D := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨(max 1 D)⁻¹, max 1 D, inv_pos.mpr hpos, hpos, fun x y hy => ?_⟩
  let p : ↥a.s × ↥a.s := (⟨a.pick x, a.sel x⟩, ⟨a.pick (f x), a.sel (f x)⟩)
  have hb := max_le_iff.mp ((hD (mem_range_self p)).trans (le_max_right 1 D))
  have hrad := inv_le_of_inv_le₀ (hr p) hb.1
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    h p x ⟨a.hit x, a.hit (f x)⟩ _ (closedBall_subset_closedBall hrad hy)
  exact ⟨h1, h2, h3, h4, h5.trans (mul_le_mul_of_nonneg_right hb.2 (Real.rpow_nonneg dist_nonneg _))⟩

end LedrappierYoung
