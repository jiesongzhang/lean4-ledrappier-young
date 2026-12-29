import InvariantGraphs.Partitions
import SmoothDynamics.ConditionalTower
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Comparing a reference kernel with a conditional law

In each coarse atom, weight the reference measure on the observed
fibre by the reciprocal of the conditional mass of that fibre. After
averaging, this counts each point of the reference measure at most once.
The argument uses Tonelli and needs no enumeration of the fibres.
-/

open MeasureTheory ProbabilityTheory Set InvariantGraphs
open SmoothDynamics.ConditionalPlaques
open scoped ENNReal

namespace LedrappierYoung

variable {X Y : Type} [mX : MeasurableSpace X] [MeasurableSpace Y]

private theorem lintegral_fibre_ratio_le_aux [MeasurableEq Y]
    (α ν : Measure X) [IsFiniteMeasure α] [IsFiniteMeasure ν]
    {b : X → Y} (hb : Measurable b) {S : Set X} (hS : MeasurableSet S) :
    (∫⁻ y, ν (S ∩ {z | b z = b y}) / α {z | b z = b y} ∂α) ≤ ν S := by
  let E (y : X) := {z | b z = b y}
  have hE (y) : MeasurableSet (E y) := measurableSet_eq_fun hb measurable_const
  let D := {p : X × X | b p.2 = b p.1}
  have hD : MeasurableSet D :=
    measurableSet_eq_fun (hb.comp measurable_snd) (hb.comp measurable_fst)
  have hm : Measurable (fun y => α (E y)) :=
    measurable_measure_prodMk_left (ν := α) hD
  let u (y z : X) := (S ∩ E y).indicator (fun _ => (α (E y))⁻¹) z
  have hu : Measurable (Function.uncurry u) :=
    ((hm.comp measurable_fst).inv).indicator ((measurable_snd hS).inter hD)
  calc
    _ = ∫⁻ y, ∫⁻ z, u y z ∂ν ∂α := by
      refine lintegral_congr fun y => ?_
      rw [ENNReal.div_eq_inv_mul]
      exact (lintegral_indicator_const (μ := ν) (hS.inter (hE y)) _).symm
    _ = ∫⁻ z, ∫⁻ y, u y z ∂α ∂ν := lintegral_lintegral_swap hu.aemeasurable
    _ ≤ ∫⁻ z, S.indicator 1 z ∂ν := by
      refine lintegral_mono fun z => ?_
      by_cases hz : z ∈ S
      · have he : (fun y => u y z) = (E z).indicator (fun _ => (α (E z))⁻¹) := by
          funext y
          by_cases h : b y = b z
          · have hy : z ∈ S ∩ E y := ⟨hz, h.symm⟩
            unfold u
            rw [indicator_of_mem hy, indicator_of_mem (show y ∈ E z from h)]
            simp only [E, h]
          · have hy : z ∉ S ∩ E y := fun h' => h (Eq.symm h'.2)
            unfold u
            rw [indicator_of_notMem hy, indicator_of_notMem (show y ∉ E z from h)]
        rw [he, lintegral_indicator_const (hE z), indicator_of_mem hz, mul_comm]
        exact ENNReal.mul_inv_le_one _
      · have he (y) : u y z = 0 := indicator_of_notMem (show z ∉ S ∩ E y from fun h => hz h.1) _
        simp only [he, lintegral_zero, indicator_of_notMem hz, le_refl]
    _ = ν S := lintegral_indicator_one hS

/-- The integral of the ratio of the masses of the observed fibre is at
most one. More generally the numerator can be restricted to any fixed
measurable test set, giving a bound by its average reference mass. -/
theorem lintegral_fibre_ratio_le [StandardBorelSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {L : Label X} (κ : @Kernel X X L.alg mX)
    [IsMarkovKernel κ] [StandardBorelSpace Y] {b : X → Y} (hb : Measurable b)
    {S : Set X} (hS : MeasurableSet S) :
    (∫⁻ x, κ x (S ∩ {y | b y = b x}) / L.law μ x {y | b y = b x} ∂μ) ≤
      ∫⁻ x, κ x S ∂μ := by
  let f (x : X) := κ x (S ∩ {y | b y = b x}) / L.law μ x {y | b y = b x}
  let K := (condExpKernel μ L.alg).comap id (measurable_id'' L.le)
  have hK : μ.bind K = μ := by
    ext s hs
    rw [Measure.bind_apply hs K.aemeasurable]
    exact (L.disintegration μ).total s hs
  have h := Measure.lintegral_bind_le f μ K.aemeasurable
  rw [hK] at h
  refine h.trans (lintegral_mono_ae ?_)
  filter_upwards [ae_same_label (μ := μ) L.meas] with x hx
  have he : f =ᵐ[K x] fun y => κ x (S ∩ {z | b z = b y}) / K x {z | b z = b y} := by
    filter_upwards [hx] with y hy
    have hk : κ y = κ x := by
      ext s hs
      exact (κ.measurable_coe hs).factorsThrough hy
    unfold f
    rw [hk, L.constant μ y x hy]
    rfl
  rw [lintegral_congr_ae he]
  exact lintegral_fibre_ratio_le_aux (K x) (κ x) hb hS

end LedrappierYoung
