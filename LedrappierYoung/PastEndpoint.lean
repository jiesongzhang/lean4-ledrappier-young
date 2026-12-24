import LedrappierYoung.LabelStep
import Terminal

/-!
# The entropy endpoint for an almost sure past partition

A label may separate more points than the past on an exceptional null
set. The conditional law given the past is concentrated on the full
measure set where the two partitions agree. Restriction to the label
fibre therefore leaves this law unchanged.
-/

open MeasureTheory Filter Set ErgodicTheory.Entropy InvariantGraphs
open SmoothDynamics.Subordinate SmoothDynamics.ConditionalTower SmoothDynamics.ConditionalPlaques

namespace LedrappierYoung

variable {X I : Type} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace I] [StandardBorelSpace I]

/-- If a label refines an observation everywhere and the converse holds
on a conull set, the two conditional laws agree almost surely. -/
private theorem law_eq_of_conull_refinement {μ : Measure X} [IsProbabilityMeasure μ]
    {L : Label X} {E : Set X} {f : X → I} (hf : Measurable f)
    (he : ∀ᵐ x ∂μ, x ∈ E) (hp : ∀ x y, L.l x = L.l y → f x = f y)
    (hpeq : ∀ x ∈ E, ∀ y ∈ E, f x = f y → L.l x = L.l y) :
    ∀ᵐ x ∂μ, law μ f x = law μ L.l x := by
  have hr := ae_restrict_fiber (μ := μ) L.meas (Fast.algebra_le hf L.meas hp)
  filter_upwards [hr, he, ae_same_label (μ := μ) hf, ae_ae_condExpKernel hf.comap_le he]
    with x hx hxE hsame hfull
  have h : {y | L.l y = L.l x} =ᵐ[law μ f x] univ := by
    filter_upwards [hsame, hfull] with y hy hyE
    exact iff_of_true (hpeq y hyE x hxE hy) (mem_univ y)
  specialize hx x
  rwa [Measure.restrict_congr_set h, Measure.restrict_univ, measure_congr h,
    measure_univ, one_smul] at hx

/-- An increasing label with a finite incoming symbol and an almost sure
past description realizes KS entropy if its forward itinerary separates
points on a conull set. -/
theorem past_endpoint [Fintype I] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X ≃ X} {L : Label X} {a : X → I} {E : Set X}
    (ht : Ergodic T μ) (ha : Measurable a) (hE : MeasurableSet E)
    (he : ∀ᵐ x ∂μ, x ∈ E) (hp : ∀ x y, L.l x = L.l y → past T a x = past T a y)
    (hpeq : ∀ x ∈ E, ∀ y ∈ E, past T a x = past T a y → L.l x = L.l y)
    (hstep : ∀ x y, L.l (T x) = L.l (T y) ↔ a (T x) = a (T y) ∧ L.l x = L.l y)
    (hgen : ∃ V : Set X, MeasurableSet V ∧ (∀ᵐ x ∂μ, x ∈ V) ∧
      Set.InjOn (fun x (n : ℕ) => L.l (T^[n] x)) V) :
    (PartialEntropy.value L.alg μ T : EReal) = ksEntropy μ T := by
  have hi := GeometricBound.inverse_measurable ht.measurable
  have hm := measurable_past hi ha
  obtain ⟨V, hV, hv, hsep⟩ := hgen
  let W := V ∩ ⋂ n : ℕ, (T^[n]) ⁻¹' E
  have hW : MeasurableSet W := hV.inter (.iInter fun n => ht.measurable.iterate n hE)
  have hw : ∀ᵐ x ∂μ, x ∈ W := by
    have hall := ae_all_iff.mpr fun n =>
      (ht.toMeasurePreserving.iterate n).quasiMeasurePreserving.ae he
    filter_upwards [hv, hall] with x hx h
    exact ⟨hx, mem_iInter.mpr h⟩
  have hwsep : InjOn (fun x (n : ℕ) => past T a (T^[n] x)) W := by
    intro x hx y hy h
    apply hsep hx.1 hy.1
    funext n
    exact hpeq _ (mem_iInter.mp hx.2 n) _ (mem_iInter.mp hy.2 n) (congrFun h n)
  have hterm := Terminal.pastEntropy_eq_ksEntropy ht.toMeasurePreserving hi ha
    (generating_of_injOn ht.measurable hm hW hw hwsep)
  let P : Block X := ⟨I, inferInstance, inferInstance, inferInstance, a ∘ T, ha.comp ht.measurable⟩
  have H : RefinesBy T L P := hstep
  rw [H.entropy ht.measurable, ← hterm]
  apply congrArg (fun r : ℝ => (r : EReal))
  let R := PartitionBridge.symbol μ (ha.comp ht.measurable)
  change condEntropy μ L.alg R.cells = condEntropy μ (pastAlg T a) R.cells
  rw [condEntropy_def, condEntropy_def]
  apply integral_congr_ae
  filter_upwards [law_eq_of_conull_refinement hm he hp hpeq] with x hx
  exact congrArg (fun ν : Measure X => ∑ i, Real.negMulLog (ν (R.cells i)).toReal) hx.symm

end LedrappierYoung
