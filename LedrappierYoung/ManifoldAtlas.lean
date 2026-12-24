import LedrappierYoung.ScaledAtlas
import LedrappierYoung.ScaleDerivative
import LedrappierYoung.PairDerivative
import SmoothDynamicsErgodic.Generator

/-!
# Uniform chart data for a compact Riemannian manifold

A fixed rescaling by the radius of the compact-pair derivative estimate
works at every centre. The selected coordinate derivative is the matrix
of the actual tangent map, including across changes of chart index.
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

variable [CompactSpace X] {α : ℝ}

theorem regular_model (P : MetricPatches a O B) (hf : ContMDiff I(d) I(d) 1 f)
    (hh : ChartHolder d f α) :
    ∃ c M : ℝ, 0 < c ∧
      (∀ x, closedBall (read a x x) (c * 3) ⊆ read a x '' domain a O f x) ∧
      AmbientDerivative univ (model a f c) (mat a a f) M α := by
  obtain ⟨r, C, hr, _, hb⟩ := P.pair_derivative hf.continuous hh
  let c := r / 3
  have hc : 0 < c := by unfold c; positivity
  have hrad : c * 3 = r := div_mul_cancel₀ _ (by norm_num)
  have hg (x : X) (v : V(d)) (hv : v ∈ closedBall (chartAt V(d) (a.pick x) x) r) :
      step a f x =ᶠ[𝓝 v]
        (chartAt V(d) (a.pick (f x))) ∘ f ∘ (chartAt V(d) (a.pick x)).symm := by
    obtain ⟨ht, _, hw, _⟩ := hb x v hv
    exact step_germ a hf.continuous ht (P.fits _ hw)
  refine ⟨c, max 1 (C * c ^ α), hc, ?_, ?_⟩
  · intro x v hv
    rw [read_eq a (center a x), hrad] at hv
    obtain ⟨ht, hu, hw, _⟩ := hb x v hv
    exact ⟨_, ⟨hu, hw⟩, (read_eq a (P.fits _ hu)).trans
      ((chartAt V(d) (a.pick x)).right_inv ht)⟩

  · apply scale_derivative (a := fun x => read a x x) (g := step a f) hh.pos hc hrad.le
    · intro x
      rw [read_eq a (center a x)]
      exact (chart_matrix a hf x).congr_of_eventuallyEq
        (hg x _ (mem_closedBall_self hr.le))
    · intro x v hv
      rw [read_eq a (center a x)] at hv ⊢
      obtain ⟨_, _, _, hd, he⟩ := hb x v hv
      rw [(hg x v hv).fderiv_eq, (hg x _ (mem_closedBall_self hr.le)).fderiv_eq]
      exact ⟨hd.congr_of_eventuallyEq (hg x v hv), he⟩

variable [BorelSpace X] {T : X ≃ᵐ X}

theorem manifold_atlas (P : MetricPatches a O B) (hi : ContMDiff I(d) I(d) 1 T.symm)
    (hh : ChartHolder d T.symm α) :
    ∃ D p g B' M u, AmbientCharts T.toEquiv univ D p g B' ∧
      AmbientDerivative univ g (mat a a T.symm) M α ∧
      0 < u ∧ ∀ x, closedBall x u ⊆ D x := by
  obtain ⟨c, M, hc, hcover, hd⟩ := regular_model P hi hh
  obtain ⟨L, hL⟩ := ambient P (T := T.toEquiv) T.symm.measurable hc hcover
  obtain ⟨u, hu, hball⟩ := collar P hi.continuous
  exact ⟨_, _, _, L, M, u, hL, hd, hu, hball⟩

end Atlas

end LedrappierYoung
