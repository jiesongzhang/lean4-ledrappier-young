import LedrappierYoung.NormalizedVolume
import LedrappierYoung.GeometricVolume
import LedrappierYoung.BandJacobian

/-!
# Two bounds for tubes on a fast band

The lower bound uses the actual sum of log determinants of the
derivative. Closed tail sections at a strictly slower rate are finite.
-/

open MeasureTheory ErgodicTheory Bundle Manifold Set Filter
open SmoothDynamics.Frame
open scoped Matrix.Norms.L2Operator ENNReal

namespace LedrappierYoung.RegularSplitting

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," X ")" => (fun x : X => TangentSpace I(d) x)

variable {d k : ℕ} {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [ChartedSpace V(d) X] [IsManifold I(d) 1 X] [RiemannianBundle TX(d,X)]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X}
    {a : Choice d X} {O : X → Set X} {B : ℝ} {U : Set X} {lam : Fin k → ℝ}
    {E : Fin k → X → Submodule ℝ V(d)} {rank : Finset (Fin k) → ℕ}
    (R : RegularSplitting μ T (gen a T) U k lam E rank)
    (P : MetricPatches a O B) (ht : Ergodic T μ)
    (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    {α : ℝ} (hh : ChartHolder d T.symm α)

include R P ht hf hi hh

set_option maxHeartbeats 1000000 in
theorem band_tube_lower (i : Fin k) (v : ℝ) (hv : InGap lam i v) :
    TubeLower μ T v (rank (Finset.Iic i)) (R.logJac (Finset.Iic i)) := by
  obtain ⟨_, _, _, _, _, _, hP, hF, hu, hball⟩ := Atlas.manifold_atlas P hi hh
  obtain ⟨_, hK⟩ := generator_bound a hf hi
  rw [← inverse_generator a hf hi] at hF
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hk, G, F⟩ :=
    R.ambient_data hf.continuous hi.continuous hK hP hF hu hball
  obtain ⟨t, ht', htv⟩ := hv.lower
  obtain ⟨s, hvs, hs⟩ := exists_between hv.2.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨GS⟩, ⟨GW⟩, ⟨GV⟩,
    hfast, hslow, hmargin, _, hθ, hθη, _, _, H, hder⟩ :=
    R.inclusive_preparation (le_max_left _ _) hk G F i ht'.2.2 (max_lt hv.1 htv) hvs hs
  refine H.tube_lower hder ht.toMeasurePreserving R.set R.full R.inv GS GW GV hfast hslow
    hmargin ((half_lt_self hθ).trans hθη) hv.1 ?_
  intro x
  rw [logJac, T.apply_symm_apply]
  change blockLog (R.step (Finset.Iic i) x) = -blockLog (R.step (Finset.Iic i) x).symm
  rw [blockLog_symm, neg_neg]

theorem band_tails (i : Fin k) (v : ℝ) (hv : InGap lam i v) :
    ∀ᵐ x ∂μ, ∀ N, μH[(rank (Finset.Iic i) : ℝ)]
      (Prod.mk x ⁻¹' tailSection T.toEquiv v N) ≠ ∞ := by
  obtain ⟨t, ht', htv⟩ := hv.lower
  filter_upwards [R.disks_on_tail P ht hf hi hh i ht' htv hv.2.1] with x hx N
  obtain ⟨j, hj, hsub⟩ := hx N
  exact ne_top_of_le_ne_top hj.hausdorff_closedBall_ne_top
    (measure_mono (hsub.trans (image_mono Metric.ball_subset_closedBall)))

end LedrappierYoung.RegularSplitting
