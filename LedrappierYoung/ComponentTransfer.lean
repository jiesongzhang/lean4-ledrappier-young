import InvariantGraphs.ConditionalLaw
import PaperLib.Probability.Ergodic.ErgodicDecomposition

/-!
# Passing from ergodic components to the original measure

A measurable event of full measure in almost every component has full
measure in the original space. For an observable constant almost surely
in each component, test the agreement of two samples from that component.
This avoids any measurability requirement on the assigned constants.
-/

open MeasureTheory ProbabilityTheory Filter

namespace LedrappierYoung

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ]

/-- Transfer a measurable assertion from almost every component. -/
theorem ae_of_ae_component (T : X → X) {p : X → Prop} (hp : MeasurableSet {x | p x})
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂ergodicComponentKernel μ T x, p y) :
    ∀ᵐ y ∂μ, p y := by
  have ha := Measure.ae_comp_of_ae_ae (p := p) hp h
  rwa [ergodicComponentKernel_comp_self] at ha

/-- Measurability in the completion of the original measure suffices. -/
theorem ae_of_ae_component_nullMeasurable (T : X → X) {p : X → Prop}
    (hp : NullMeasurableSet {x | p x} μ)
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂ergodicComponentKernel μ T x, p y) :
    ∀ᵐ y ∂μ, p y := by
  let s := {x | p x}
  have ha : ∀ᵐ y ∂μ, y ∈ toMeasurable μ s := by
    refine ae_of_ae_component T (p := fun y => y ∈ toMeasurable μ s)
      (measurableSet_toMeasurable μ s) ?_
    exact h.mono fun _ hx => hx.mono fun _ hy => subset_toMeasurable μ s hy
  filter_upwards [ha, hp.toMeasurable_ae_eq] with y hy he using he.mp hy

variable {Y : Type*} [MeasurableSpace Y] [MeasurableEq Y] {f g : X → Y}

/-- The componentwise constant value of a measurable observable equals its
value at almost every base point. The assignment `g` can be arbitrary. -/
theorem ae_eq_of_ae_component (T : X → X) (hf : Measurable f)
    (h : ∀ᵐ x ∂μ, f =ᵐ[ergodicComponentKernel μ T x] fun _ => g x) :
    f =ᵐ[μ] g := by
  let K := ergodicComponentKernel μ T
  have hown : ∀ᵐ x ∂μ, ∀ᵐ y ∂K x, K y = K x :=
    InvariantGraphs.ConditionalLaw.condExpKernel_own (μ := μ) (MeasurableSpace.invariants_le T)
  let P (x : X) := ∀ᵐ z ∂K x, f z = f x
  have hm : MeasurableSet {x | P x} := by
    have hd : MeasurableSet {p : X × X | f p.2 = f p.1} :=
      measurableSet_eq_fun (hf.comp measurable_snd) (hf.comp measurable_fst)
    simp only [P, ae_iff]
    exact measurableSet_eq_fun (Kernel.measurable_kernel_prodMk_left (κ := K) hd.compl)
      measurable_const
  have hc : ∀ᵐ x ∂μ, P x := by
    refine ae_of_ae_component T hm ?_
    filter_upwards [h, hown] with x hx hK
    filter_upwards [hx, hK] with y hy hKy
    unfold P
    rw [hKy, hy]
    exact hx
  filter_upwards [hc, h] with x hx hg
  change ∀ᵐ z ∂K x, f z = f x at hx
  obtain ⟨z, hz, hzg⟩ := (hx.and hg).exists
  exact hz.symm.trans hzg

/-- The same identification holds for a measurable version of the observable. -/
theorem ae_eq_of_ae_component_aemeasurable (T : X → X) (hf : AEMeasurable f μ)
    (h : ∀ᵐ x ∂μ, f =ᵐ[ergodicComponentKernel μ T x] fun _ => g x) :
    f =ᵐ[μ] g := by
  have he : ∀ᵐ x ∂μ, f =ᵐ[ergodicComponentKernel μ T x] hf.mk f := by
    apply Measure.ae_ae_of_ae_comp (p := fun y => f y = hf.mk f y)
    rw [ergodicComponentKernel_comp_self]
    exact hf.ae_eq_mk
  refine hf.ae_eq_mk.trans (ae_eq_of_ae_component T hf.measurable_mk ?_)
  filter_upwards [he, h] with x hx hx' using hx.symm.trans hx'

end LedrappierYoung
