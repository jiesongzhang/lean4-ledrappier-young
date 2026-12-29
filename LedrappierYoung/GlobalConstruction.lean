import LedrappierYoung.ComponentScale
import LedrappierYoung.SelectedIncreasing
import LedrappierYoung.IncreasingGrid

/-!
# One unstable partition for all ergodic components

A countable family of exponentially shrinking grids is fixed using
the original measure. The selected index depends measurably on
the component. Both the dimension and the partition are constructed.
-/

open MeasureTheory MeasurableSpace ProbabilityTheory ErgodicTheory Bundle Manifold Set Filter
open InvariantGraphs SmoothDynamics.Frame SmoothDynamics.FastLeaves
open SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalTower
open scoped Matrix.Norms.L2Operator Topology

namespace LedrappierYoung

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," X ")" => (fun x : X => TangentSpace I(d) x)

/-- At almost every centre of almost every component with positive
exponents, even points outside the regular set must satisfy containment. -/
def WholeUnstableAtoms (d : ℕ) {X : Type} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [CompactSpace X] [ChartedSpace V(d) X] [RiemannianBundle TX(d,X)]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X) (Q : Label X) : Prop :=
  ∀ᵐ x ∂μ, ∀ χ, LeastPositive d (ergodicComponentKernel μ T x) T χ →
    ∀ᵐ y ∂ergodicComponentKernel μ T x, ∀ z, Q.l y = Q.l z → z ∈ strongLeaf T.toEquiv χ y

variable {d : ℕ} {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X}
    [ChartedSpace V(d) X] [IsManifold I(d) 1 X] [RiemannianBundle TX(d,X)]
    [IsContinuousRiemannianBundle V(d) TX(d,X)] [IsRiemannianManifold I(d) X]

set_option maxHeartbeats 800000 in
theorem exists_unstable_partition (ht : MeasurePreserving T μ μ)
    (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    {α : ℝ} (hh : ChartHolder d T α) :
    (∃ m, UnstableDimension d μ T m) ∧ ∃ Q, UnstablePartition d μ T Q ∧ WholeUnstableAtoms d μ T Q ∧
      Q.alg ≤ MeasurableSpace.comap T Q.alg ∧
      ‹MeasurableSpace X› ≤ eventuallyMeasurableSpace
        (⨆ n : ℕ, Q.alg.comap (T^[n])) (ae μ) := by
  obtain ⟨a, O, B, P⟩ := choose_metric_patches (d := d) (X := X)
  let K := ergodicComponentKernel μ T
  let F := volumeProfile μ (gen a T) T
  let c (x : X) := profileCut (F x)
  have hF (s : ℝ) : Measurable (fun x => F x s) := by
    obtain ⟨_, hm, _, _⟩ := gen_spec a T.toEquiv hf hi measurable_id μ
    exact measurable_volumeProfile hm s
  have hown : ∀ᵐ x ∂μ, ∀ᵐ y ∂K x, F y = F x := by
    have h : ∀ᵐ x ∂μ, ∀ᵐ y ∂K x, K y = K x :=
      InvariantGraphs.ConditionalLaw.condExpKernel_own (μ := μ) (MeasurableSpace.invariants_le T)
    filter_upwards [h] with x hx
    filter_upwards [hx] with y hy
    funext s
    unfold F volumeProfile
    rw [show ergodicComponentKernel μ T y = ergodicComponentKernel μ T x from hy]
  have hscale : ∀ᵐ x ∂μ, IsUnstableDimension d (K x) T (profileRank (F x)) ∧
      ∀ χ, LeastPositive d (K x) T χ → 3 * gridRate (c x) < χ ∧
        ∀ᵐ y ∂K x, leaf T.toEquiv (gridRate (c x)) y = strongLeaf T.toEquiv χ y := by
    filter_upwards [ae_ergodic_ergodicComponentKernel ht] with x hx
    obtain ⟨_, _, _, _, _, R⟩ := derivative_splitting a (T := T) hx hf hi
    obtain ⟨_, _, _, H⟩ := R.unstable_flag P hx hf hi hh
    exact R.component_scale (R.volume_flag P hx hf hi (hh.inverse hf hi) H) hx hf hi
  constructor
  · refine ⟨fun x => profileRank (F x), measurable_profileRank hF, ?_, ?_⟩
    · intro x
      have he : F (T x) = F x := by
        funext s
        simp only [F, volumeProfile, ergodicComponentKernel_comp_apply]
      exact congrArg profileRank he
    · filter_upwards [hscale, hown] with x hx he
      exact ⟨hx.1, he.mono fun _ hy => congrArg profileRank hy⟩
  · obtain ⟨_, _, _, _, _, _, A, _, hu, hball⟩ :=
      Atlas.manifold_atlas P (T := T) hi (hh.inverse hf hi)
    obtain ⟨_, _, _, _, hπ, hj⟩ := A.embedding hu hball
    choose L hinc hL using fun n => increasing_grid (μ := μ) T hπ hj (gridRate_pos n)
    have hci (x : X) : c (T x) = c x := by
      have he : F (T x) = F x := by
        funext s
        simp only [F, volumeProfile, ergodicComponentKernel_comp_apply]
      exact congrArg profileCut he
    obtain ⟨x₀, _⟩ := hscale.exists
    let : Nonempty X := ⟨x₀⟩
    obtain ⟨Q, hincQ, hQ⟩ := select_increasing_label L (f := c) (measurable_profileCut hF)
      (T := T) hci hinc
    have hg := ae_all_iff.mpr hL
    have hl := ae_ae_condExpKernel (MeasurableSpace.invariants_le T) hg
    have hall : WholeUnstableAtoms d μ T Q := by
      filter_upwards [hscale, hown, hl] with x hx he hu'
      intro χ hχ
      filter_upwards [he, hu', (hx.2 χ hχ).2] with y hy hgrid hgap z hz
      have h' := ((hQ y z).mp hz).2
      rw [show c y = c x from congrArg profileCut hy] at h'
      rw [← hgap]
      exact (hgrid (c x)).1 z h'
    refine ⟨Q, ?_, hall, hincQ, ?_⟩
    swap
    · refine generating_of_fast_fibres (L := Q) (T := T.toEquiv) ht T.symm.measurable
        (W := Set.univ) (Eventually.of_forall fun _ => trivial) ?_
      filter_upwards [ae_all_iff.mpr hL] with x hx y _ hxy
      exact ⟨_, gridRate_pos (c x), (hx (c x)).1 y ((hQ x y).mp hxy).2⟩
    constructor
    · filter_upwards [ae_all_iff.mpr hL, ae_same_label (μ := μ) Q.meas] with x hx hq
      filter_upwards [hq] with y hy
      exact dist_tendsto_zero ((hx (c x)).1 y ((hQ x y).mp hy.symm).2) (gridRate_pos _).le
    · filter_upwards [hscale, hown, hl, hall] with x hx he hu' ha
      intro χ hχ
      have hb := (hx.2 χ hχ).1
      obtain ⟨Y, hY, hs⟩ := conull_points (he.and (hu'.and (ha χ hχ)))
      have hc (y : X) (hy : y ∈ Y) : c y = c x := congrArg profileCut (hs y hy).1
      refine ⟨Y, hY, fun y hy => ?_⟩
      obtain ⟨_, δ, hδ, h₂⟩ := (hs y hy).2.1 (c x)
      constructor
      · refine ⟨3 * gridRate (c x), mul_pos (by norm_num) (gridRate_pos _),
          hb, δ, hδ, fun z hz _ h => (hQ y z).mpr ?_⟩
        exact ⟨(hc y hy).trans (hc z hz).symm, by rw [hc y hy]; exact h₂ z h⟩
      · intro v hv hvχ
        refine ⟨1, zero_lt_one, fun z _ _ h => ?_⟩
        exact (hs y hy).2.2 z h v hv hvχ

end LedrappierYoung
