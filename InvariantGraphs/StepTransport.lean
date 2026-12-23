module

public import InvariantGraphs.Partitions
public import InvariantGraphs.ConcreteEntropy
public import ErgodicTheory.Entropy.Relative.Conjugacy
public import ErgodicTheory.Entropy.FactorGeneratorSaturate
public import ErgodicTheory.Entropy.Conditional.GivenPartition

/-!
# Transport of the partial entropy data across a factor map

Pulling a one-step observation back preserves its conditional entropy. Every
finite observation of the pullback algebra is obtained this way, even for
a nonsurjective factor map. Generation requires a measurable inverse modulo
null sets, and holds in both directions on an invariant graph.
-/

@[expose] public section

open MeasureTheory ErgodicTheory.Entropy

namespace InvariantGraphs

namespace Transport

variable {X Y : Type} {A : MeasurableSpace Y} [mX : MeasurableSpace X]
  [mY : MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} {p : X → Y}
  {T : X → X} {S : Y → Y}

omit mX mY in
theorem shift (h : Function.Semiconj p T S) (A : MeasurableSpace Y) :
    MeasurableSpace.comap T (A.comap p) = (A.comap S).comap p := by
  rw [MeasurableSpace.comap_comp, MeasurableSpace.comap_comp, show p ∘ T = S ∘ p from funext h]

omit mX mY in
theorem increasing (h : Function.Semiconj p T S) (ha : A ≤ A.comap S) :
    A.comap p ≤ (A.comap p).comap T := by
  rw [shift h]
  exact MeasurableSpace.comap_mono ha

theorem generating (hp : MeasurePreserving p μ ν) (h : Function.Semiconj p T S)
    {g : Y → X} (hg : Measurable g) (hgf : ∀ᵐ x ∂μ, g (p x) = x)
    (hgen : mY ≤ eventuallyMeasurableSpace (⨆ n : ℕ, A.comap (S^[n])) (ae ν)) :
    mX ≤ eventuallyMeasurableSpace (⨆ n : ℕ, (A.comap p).comap (T^[n])) (ae μ) := by
  have heq : (⨆ n : ℕ, (A.comap p).comap (T^[n])) =
      (⨆ n : ℕ, A.comap (S^[n])).comap p := by
    rw [MeasurableSpace.comap_iSup]
    exact iSup_congr fun n => shift (h.iterate_right n) A
  rw [heq]
  intro s hs
  obtain ⟨t, ht, he⟩ := hgen _ (hg hs)
  refine ⟨p ⁻¹' t, ⟨t, ht, rfl⟩, ?_⟩
  filter_upwards [hgf, hp.quasiMeasurePreserving.preimage_ae_eq he] with x hx hxe
  simpa only [Set.mem_preimage, hx] using hxe

/-- Extend a finite partition through the factor map, retaining every preimage
exactly. Add the null uncovered set to all cells, which preserves a.e. disjointness. -/
theorem liftPartition [IsProbabilityMeasure μ] (hp : MeasurePreserving p μ ν)
    {ι : Type} [Fintype ι] (P : MeasurePartition μ ι) (hA : A ≤ mY)
    (hP : generatedSigmaAlgebra μ P ≤ A.comap p) :
    ∃ Q : MeasurePartition ν ι, generatedSigmaAlgebra ν Q ≤ A ∧
      (fun i => p ⁻¹' Q.cells i) = P.cells := by
  have hall : ∀ i, ∃ t, MeasurableSet[A] t ∧ p ⁻¹' t = P.cells i :=
    fun i => hP _ (measurableSet_generatedSigmaAlgebra_cell P i)
  choose t ht he using hall
  let r := fun i => t i ∪ (⋃ j, t j)ᶜ
  have hm : ∀ i, MeasurableSet[A] (r i) :=
    fun i => (ht i).union (MeasurableSet.iUnion ht).compl
  have hr : ∀ i, p ⁻¹' r i = P.cells i := by
    intro i
    simp only [r, Set.preimage_union, Set.preimage_compl, Set.preimage_iUnion, he, P.cover,
      Set.compl_univ, Set.union_empty]
  let Q : MeasurePartition ν ι := {
    cells := r
    measurable := fun i => hA _ (hm i)
    aedisjoint := by
      intro i j hij
      change ν (r i ∩ r j) = 0
      rw [← hp.measure_preimage (hA _ ((hm i).inter (hm j))).nullMeasurableSet,
        Set.preimage_inter, hr, hr]
      exact P.aedisjoint hij
    cover := by
      apply Set.eq_univ_iff_forall.mpr
      intro y
      by_cases hy : y ∈ ⋃ j, t j
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
        exact Set.mem_iUnion.mpr ⟨i, Or.inl hi⟩
      · exact Set.mem_iUnion.mpr ⟨P.index_nonempty.some, Or.inr hy⟩ }
  refine ⟨Q, MeasurableSpace.generateFrom_le ?_, funext hr⟩
  rintro _ ⟨i, rfl⟩
  exact hm i

open ConcreteEntropy

variable [StandardBorelSpace X] [StandardBorelSpace Y]
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem stepBound (hp : MeasurePreserving p μ ν) (h : Function.Semiconj p T S)
    (hS : Measurable S) (hA : A ≤ mY) {b : ℝ} (hb : StepBound A ν S b) :
    StepBound (A.comap p) μ T b := by
  intro ι _ Q hQ
  rw [shift h] at hQ
  obtain ⟨P, hP, he⟩ := liftPartition hp Q ((MeasurableSpace.comap_mono hA).trans hS.comap_le) hQ
  rw [← he, condEntropy_comap_preimage_cross hp hA P]
  exact hb P hP

theorem oneStep (hp : MeasurePreserving p μ ν) (h : Function.Semiconj p T S)
    (hS : Measurable S) (hA : A ≤ mY) {b : ℝ} (hb : OneStep A ν S b) :
    OneStep (A.comap p) μ T b := by
  constructor
  · rintro _ ⟨Q, rfl⟩
    exact stepBound hp h hS hA hb.bound Q.P Q.coarser
  · intro c hc
    apply hb.2
    rintro _ ⟨Q, rfl⟩
    have hd : generatedSigmaAlgebra μ (Q.P.pulledBack hp) ≤ (A.comap p).comap T := by
      rw [comap_generatedSigmaAlgebra_pulledBack, shift h]
      exact MeasurableSpace.comap_mono Q.coarser
    exact hc ⟨⟨Q.n, Q.P.pulledBack hp, hd⟩, condEntropy_comap_preimage_cross hp hA Q.P⟩

end Transport

open ConcreteEntropy MeasurableSpace

variable {X Y : Type} [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
  [StandardBorelSpace X] [StandardBorelSpace Y] {μ : Measure X} {ν : Measure Y}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {p : X → Y} {T : X → X} {S : Y → Y}

structure ObservationData (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X)
    (L : Label X) (h : ℝ) : Prop where
  inc : L.alg ≤ MeasurableSpace.comap T L.alg
  gen : mX ≤ eventuallyMeasurableSpace (⨆ n : ℕ, MeasurableSpace.comap (T^[n]) L.alg) (ae μ)
  step : OneStep L.alg μ T h

/-- Information used from the second partition in a comparison. -/
structure Target (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X)
    (L : Label X) (h : ℝ) : Prop where
  inc : L.alg ≤ MeasurableSpace.comap T L.alg
  gen : mX ≤ eventuallyMeasurableSpace (⨆ n : ℕ, MeasurableSpace.comap (T^[n]) L.alg) (ae μ)
  bound : StepBound L.alg μ T h

theorem ObservationData.pull (hp : MeasurePreserving p μ ν)
    (h : Function.Semiconj p T S) (hS : Measurable S)
    {g : Y → X} (hg : Measurable g) (hgf : ∀ᵐ x ∂μ, g (p x) = x)
    {L : Label Y} {b : ℝ} (H : ObservationData ν S L b) :
    ObservationData μ T (L.pull p hp.measurable) b := by
  have he : (L.pull p hp.measurable).alg = L.alg.comap p :=
    by rw [MeasurableSpace.comap_comp]; rfl
  constructor
  · rw [he]
    exact Transport.increasing h H.inc
  · rw [he]
    exact Transport.generating hp h hg hgf H.gen
  · rw [he]
    exact Transport.oneStep hp h hS L.le H.step

theorem ObservationData.target {L : Label X} {b : ℝ} (H : ObservationData μ T L b) :
    Target μ T L b := ⟨H.inc, H.gen, H.step.bound⟩

end InvariantGraphs
