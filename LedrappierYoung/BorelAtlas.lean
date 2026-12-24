import LedrappierYoung.MetricPatches

/-!
# Measurable extensions of the selected charts

An open partial homeomorphism carries no measurability requirement off
its source. Extend each fixed chart first and then apply the finite Borel
selector. The extension agrees on a neighbourhood wherever it is used
for differentiation.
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

namespace Atlas

open scoped Classical

variable (a : Choice d X)

def read (x y : X) : V(d) :=
  let e := chartAt V(d) (a.pick x)
  e.source.piecewise e (fun _ => 0) y

def write (x : X) (v : V(d)) : X :=
  let e := chartAt V(d) (a.pick x)
  e.target.piecewise e.symm (fun _ => a.pick x) v

def step (f : X → X) (x : X) (v : V(d)) : V(d) :=
  read a (f x) (f (write a x v))

theorem read_eq {x y : X} (h : y ∈ (chartAt V(d) (a.pick x)).source) :
    read a x y = chartAt V(d) (a.pick x) y :=
  by simp only [read, piecewise_eq_of_mem _ _ _ h]

theorem write_eq {x : X} {v : V(d)} (h : v ∈ (chartAt V(d) (a.pick x)).target) :
    write a x v = (chartAt V(d) (a.pick x)).symm v :=
  by simp only [write, piecewise_eq_of_mem _ _ _ h]

theorem write_read {x y : X} (h : y ∈ (chartAt V(d) (a.pick x)).source) :
    write a x (read a x y) = y := by
  rw [read_eq a h, write_eq a ((chartAt V(d) (a.pick x)).map_source h)]
  exact (chartAt V(d) (a.pick x)).left_inv h

theorem center (x : X) : x ∈ (chartAt V(d) (a.pick x)).source := by
  rw [← TangentBundle.trivializationAt_baseSet (I := I(d))]
  exact a.fits _ (a.hit x)

theorem step_center (f : X → X) (x : X) :
    step a f x (read a x x) = read a (f x) (f x) := by
  unfold step
  rw [write_read a (center a x)]

theorem step_germ {f : X → X} (hf : Continuous f) {x : X} {v : V(d)}
    (hv : v ∈ (chartAt V(d) (a.pick x)).target)
    (hw : f ((chartAt V(d) (a.pick x)).symm v) ∈ (chartAt V(d) (a.pick (f x))).source) :
    step a f x =ᶠ[𝓝 v]
      (chartAt V(d) (a.pick (f x))) ∘ f ∘ (chartAt V(d) (a.pick x)).symm := by
  let e := chartAt V(d) (a.pick x)
  let t := chartAt V(d) (a.pick (f x))
  have H : ContinuousAt (f ∘ e.symm) v := hf.continuousAt.comp (e.symm.continuousAt hv)
  filter_upwards [e.open_target.mem_nhds hv, H.preimage_mem_nhds
    (t.open_source.mem_nhds hw)] with w h₁ h₂
  unfold step
  rw [write_eq a h₁]
  exact read_eq a h₂

variable [BorelSpace X]

private theorem selected {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
    (g : X → Y → Z) (hg : ∀ i, Measurable (g i)) :
    Measurable (fun z : X × Y => g (a.pick z.1) z.2) := by
  intro S hS
  have eq : (fun z : X × Y => g (a.pick z.1) z.2) ⁻¹' S =
      ⋃ i : ↥a.s, (a.pick ∘ Prod.fst) ⁻¹' {i.val} ∩ (g i.val ∘ Prod.snd) ⁻¹' S := by
    ext z
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, Function.comp_apply,
      mem_singleton_iff]
    constructor
    · exact fun hz => ⟨⟨a.pick z.1, a.sel z.1⟩, rfl, hz⟩
    · rintro ⟨i, hi, hz⟩
      rwa [hi]
  rw [eq]
  exact MeasurableSet.iUnion fun i => ((measurableSet_singleton i.val).preimage
    (a.meas.comp measurable_fst)).inter (hS.preimage ((hg i.val).comp measurable_snd))

theorem measurable_read : Measurable (Function.uncurry (read a)) := by
  apply selected a (fun i => (chartAt V(d) i).source.piecewise (chartAt V(d) i) (fun _ => 0))
  intro i
  exact (chartAt V(d) i).continuousOn.measurable_piecewise continuousOn_const
    (chartAt V(d) i).open_source.measurableSet

theorem measurable_write : Measurable (Function.uncurry (write a)) := by
  apply selected a (fun i => (chartAt V(d) i).target.piecewise (chartAt V(d) i).symm (fun _ => i))
  intro i
  exact (chartAt V(d) i).symm.continuousOn.measurable_piecewise continuousOn_const
    (chartAt V(d) i).open_target.measurableSet

theorem measurable_step {f : X → X} (hf : Measurable f) :
    Measurable (Function.uncurry (step a f)) :=
  (measurable_read a).comp ((hf.comp measurable_fst).prodMk (hf.comp (measurable_write a)))

end Atlas

end LedrappierYoung
