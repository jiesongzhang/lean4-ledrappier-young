import LedrappierYoung.DiskExhaustion
import LedrappierYoung.PlaqueVolume
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Absolute continuity in smooth plaque coordinates

An exhaustion of the strong leaf by open disks lets us test absolute
continuity against Euclidean volume in the parameters of smooth plaques.
The test applies to arbitrary subsets of the parameter ball.
-/

open MeasureTheory Metric Set Manifold

namespace LedrappierYoung

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))

/-- A measure gives zero mass to the image of every Lebesgue null
subset of the open unit parameter ball. -/
def PlaqueAC {X : Type} [MeasurableSpace X] {m : ℕ} (ν : Measure X) (j : V(m) → X) : Prop :=
  ∀ S ⊆ ball (0 : V(m)) 1, volume S = 0 → ν (j '' S) = 0

variable {d k m : ℕ} {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [ChartedSpace V(d) X] [IsManifold I(d) 1 X] {T : X ≃ X}
    {W : ∀ x : X, Submodule ℝ (TangentSpace I(d) x)} {x : X} {t b : ℝ}
    {j : V(m) → X} {lam : Fin k → ℝ} {i : Fin k} {ν : Measure X}

/-- On the closed parameter ball, ambient Hausdorff null sets correspond
exactly to Lebesgue null sets in the plaque coordinates. -/
theorem SmoothPlaque.hausdorff_image_eq_zero_iff_volume (hj : SmoothPlaque T W x t j)
    {S : Set V(m)} (hS : S ⊆ closedBall 0 1) :
    μH[(m : ℝ)] (j '' S) = 0 ↔ volume S = 0 := by
  have he : μH[Module.finrank ℝ V(m)] S = 0 ↔ volume S = 0 := by
    constructor
    · intro h
      rw [Measure.isAddLeftInvariant_eq_smul (volume : Measure V(m)) μH[Module.finrank ℝ V(m)],
        smul_apply, h, smul_zero]
    · intro h
      rw [Measure.isAddLeftInvariant_eq_smul μH[Module.finrank ℝ V(m)] (volume : Measure V(m)),
        smul_apply, h, smul_zero]
  rw [finrank_euclideanSpace_fin] at he
  exact (hj.hausdorff_image_eq_zero_iff hS).trans he

/-- On a strong leaf exhausted by smooth disks, absolute continuity
can be checked in all plaque coordinates with rates in the gap. -/
theorem DiskExhaustion.ac_iff (H : DiskExhaustion T lam i W x m b)
    (hν : ∀ᵐ y ∂ν, y ∈ strongLeaf T (lam i) x) :
    ν ≪ μH[(m : ℝ)] ↔
      ∀ t, InGap lam i t → ∀ j : V(m) → X, SmoothPlaque T W x t j → PlaqueAC ν j := by
  constructor
  · intro hac t _ j hj S hS hzero
    exact hac ((hj.hausdorff_image_eq_zero_iff_volume
      (hS.trans ball_subset_closedBall)).mpr hzero)
  · intro h S hS
    obtain ⟨f, hf, _, hleaf⟩ := H
    have hz (n : ℕ) : ν (f n '' (ball 0 1 ∩ f n ⁻¹' S)) = 0 := by
      obtain ⟨t, ht, _, hj⟩ := hf n
      refine h t ht (f n) hj _ inter_subset_left ?_
      have hsub : ball 0 1 ∩ f n ⁻¹' S ⊆ closedBall 0 1 :=
        fun _ hu => ball_subset_closedBall hu.1
      apply (hj.hausdorff_image_eq_zero_iff_volume hsub).mp
      refine measure_mono_null ?_ hS
      rintro _ ⟨_, hu, rfl⟩
      exact hu.2
    rw [← hleaf] at hν
    have havoid := ae_all_iff.mpr fun n => measure_eq_zero_iff_ae_notMem.mp (hz n)
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hν, havoid] with y hy hny hyS
    obtain ⟨n, u, hu, rfl⟩ := mem_iUnion.mp hy
    exact hny n ⟨u, ⟨hu, hyS⟩, rfl⟩

end LedrappierYoung
