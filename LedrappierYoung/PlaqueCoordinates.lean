import LedrappierYoung.CountableDimension
import LedrappierYoung.SmoothPlaque

/-!
# Exact dimensions in plaque coordinates

Normalize the restriction to a positive-mass subset of a plaque and
lift it to the parameter space. Only distances inside the parameter
set matter, so the chart can be arbitrary outside that set.
-/

open MeasureTheory Metric Filter Set Manifold TopologicalSpace
open InvariantGraphs.LedrappierYoung SmoothDynamics.LocalDimension SmoothDynamicsErgodic

namespace LedrappierYoung

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

private theorem measurable_on_full_set {S : Type} [MetricSpace S] [MeasurableSpace S]
    [BorelSpace S] {f : S → X} {D : Set S} {ρ : Measure S} (x : X)
    (hf : ContinuousOn f D) (hm : MeasurableSet D) (hD : ∀ᵐ u ∂ρ, u ∈ D) :
    AEMeasurable f ρ := by
  classical
  refine ⟨D.piecewise f (fun _ => x), hf.measurable_piecewise continuousOn_const hm, ?_⟩
  filter_upwards [hD] with u hu
  simp [hu]

variable [SecondCountableTopology X]

/-- Lift any positive-mass measurable part of a bi-Lipschitz image to
an exact-dimensional probability in the parameter space. -/
theorem exact_coordinates_of_bilipschitz {S : Type} [MetricSpace S] [MeasurableSpace S]
    [BorelSpace S] [SecondCountableTopology S] [Nonempty S]
    {j : S → X} {D : Set S} {B C : ℝ} (hD : MeasurableSet D) (hB : 0 < B) (hC : 0 < C)
    (hpair : ∀ u ∈ D, ∀ v ∈ D, dist u v ≤ C * dist (j u) (j v) ∧
      dist (j u) (j v) ≤ B * dist u v)
    {ν : Measure X} [IsProbabilityMeasure ν] {δ : ℝ} (hd : Exact ν δ)
    {A : Set X} (hm : MeasurableSet A) (hp : 0 < ν A) (hs : A ⊆ j '' D) :
    ∃ ρ : Measure S, IsProbabilityMeasure ρ ∧ (∀ᵐ u ∂ρ, u ∈ D ∧ j u ∈ A) ∧
      ρ.map j = (ν A)⁻¹ • ν.restrict A ∧ Exact ρ δ := by
  classical
  let α := (ν A)⁻¹ • ν.restrict A
  letI : IsProbabilityMeasure α := ⟨by
    unfold α
    rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel hp.ne' (measure_ne_top ν A)]⟩
  have hac : α ≪ ν := Measure.absolutelyContinuous_restrict.smul_left _
  have hda := exact_of_absolutelyContinuous hac hd
  have hA : ∀ᵐ y ∂α, y ∈ A := Measure.ae_smul_measure (ae_restrict_mem hm) _
  have hsurj (y : X) (hy : y ∈ A) : ∃ u ∈ D, j u = y := hs hy
  choose! f hmem hright using hsurj
  have hfL : LipschitzOnWith ⟨C, hC.le⟩ f A := by
    apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    have h := (hpair (f y) (hmem y hy) (f z) (hmem z hz)).1
    rw [hright y hy, hright z hz] at h
    exact h
  let u₀ := Classical.choice ‹Nonempty S›
  have hf := measurable_on_full_set u₀ hfL.continuousOn hm hA
  let ρ := α.map f
  letI : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hf).mpr inferInstance
  have hρ : ∀ᵐ u ∂ρ, u ∈ D :=
    (ae_map_iff hf (p := fun u => u ∈ D) hD).mpr (hA.mono hmem)
  have hjL : LipschitzOnWith ⟨B, hB.le⟩ j D :=
    LipschitzOnWith.of_dist_le_mul fun u hu v hv => (hpair u hu v hv).2
  have hj := measurable_on_full_set (j u₀) hjL.continuousOn hD hρ
  have hback : ρ.map j = α := by
    have heq : j ∘ f =ᵐ[α] id := hA.mono fun y hy => hright y hy
    exact (AEMeasurable.map_map_of_aemeasurable hj hf).trans
      ((Measure.map_congr heq).trans Measure.map_id)
  have hAρ : ∀ᵐ u ∂ρ, j u ∈ A :=
    ae_of_ae_map hj (p := fun y => y ∈ A) (by rw [hback]; exact hA)
  have hdim : ∀ᵐ y ∂α, HasLocalDimension ρ (f y) δ := by
    filter_upwards [hda.1, hA] with y hy hyA
    refine hy.map_of_ae_dist hf hC hB ?_
    filter_upwards [hA] with z hz
    have h := hpair (f z) (hmem z hz) (f y) (hmem y hyA)
    rw [hright z hz, hright y hyA] at h
    exact h
  have hdimρ : ∀ᵐ u ∂ρ, HasLocalDimension ρ u δ := by
    have hmap := ae_of_ae_map hj (p := fun y => HasLocalDimension ρ (f y) δ)
      (by rw [hback]; exact hdim)
    filter_upwards [hmap, hAρ, hρ] with u hu huA huD
    have h := (hpair (f (j u)) (hmem _ huA) u huD).1
    rw [hright _ huA, dist_self, mul_zero] at h
    have hid := dist_eq_zero.mp (le_antisymm h dist_nonneg)
    rwa [hid] at hu
  exact ⟨ρ, inferInstance, hρ.and hAρ, hback, hdimρ, dimensions_of_exact hdimρ⟩

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))

/-- The dimension of an exact probability is unchanged in smooth plaque
coordinates after conditioning on any positive-mass part of the plaque. -/
theorem SmoothPlaque.exact_coordinates {d m : ℕ} [ChartedSpace V(d) X] [IsManifold I(d) 1 X]
    {T : X ≃ X} {W : ∀ x : X, Submodule ℝ (TangentSpace I(d) x)}
    {x : X} {t : ℝ} {j : V(m) → X} (hj : SmoothPlaque T W x t j)
    {ν : Measure X} [IsProbabilityMeasure ν] {δ : ℝ} (hd : Exact ν δ)
    {A : Set X} (hm : MeasurableSet A) (hp : 0 < ν A) (hs : A ⊆ j '' closedBall 0 1) :
    ∃ ρ : Measure V(m), IsProbabilityMeasure ρ ∧ (∀ᵐ u ∂ρ, ‖u‖ ≤ 1 ∧ j u ∈ A) ∧
      ρ.map j = (ν A)⁻¹ • ν.restrict A ∧ Exact ρ δ := by
  obtain ⟨B, C, hB, hC, hpair⟩ := hj.bounds
  have hdist (u : V(m)) (hu : u ∈ closedBall 0 1) (v : V(m)) (hv : v ∈ closedBall 0 1) :
      dist u v ≤ C * dist (j u) (j v) ∧ dist (j u) (j v) ≤ B * dist u v := by
    have h := hpair u (by simpa using hu) v (by simpa using hv)
    refine ⟨h.1, ?_⟩
    simpa only [Function.iterate_zero_apply, scale, Nat.cast_zero, zero_mul,
      Real.exp_zero, mul_one] using h.2 0
  simpa only [mem_closedBall, dist_zero_right] using
    exact_coordinates_of_bilipschitz measurableSet_closedBall hB hC hdist hd hm hp hs

end LedrappierYoung
