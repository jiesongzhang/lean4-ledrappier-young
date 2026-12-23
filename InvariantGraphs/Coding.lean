module

public import ErgodicTheory.Entropy.Conditional.GivenPartition
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
public import InvariantGraphs.Labels

/-!
# Finite coding of heavy conditional atoms

Embed a standard Borel label space in the real line. If a label has conditional
mass at least 1/K, the jump interval of its conditional CDF contains one of the
K grid points j/K. The first such point identifies the label measurably given
the conditioning σ-algebra. This works even for uncountable label spaces and
allows a diffuse part in the conditional distribution.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory ErgodicTheory.Entropy

namespace InvariantGraphs.Quantile

noncomputable section

private def index (k : ℕ) (u : ℝ) : Fin (k+1) :=
  ⟨min ⌊u * ((k : ℝ) + 1)⌋₊ k, Nat.lt_succ_of_le (min_le_right _ _)⟩

private def grid {k : ℕ} (j : Fin (k+1)) : ℝ :=
  ((j.val : ℝ) + 1) / ((k : ℝ) + 1)

private theorem measurable_index (k : ℕ) : Measurable (index k) := by
  let clip : ℕ → Fin (k+1) := fun n => ⟨min n k, Nat.lt_succ_of_le (min_le_right _ _)⟩
  exact (measurable_of_countable clip).comp
    (measurable_id.mul_const ((k : ℝ) + 1)).nat_floor

private theorem index_spec (k : ℕ) {u p : ℝ} (hu : 0 ≤ u)
    (hp : 1 / ((k : ℝ) + 1) ≤ p) (hs : u + p ≤ 1) :
    u < grid (index k u) ∧ grid (index k u) ≤ u + p := by
  have hK : 0 < ((k : ℝ) + 1) := by positivity
  have hv := (div_le_iff₀ hK).mp hp
  have hq := mul_le_mul_of_nonneg_right hs hK.le
  have he : ⌊u * ((k : ℝ) + 1)⌋₊ ≤ k := Nat.floor_le_of_le (by linarith)
  simp only [grid, index, min_eq_left he]
  exact ⟨(lt_div_iff₀ hK).mpr (Nat.lt_floor_add_one _),
    (div_le_iff₀ hK).mpr (by linarith [Nat.floor_le (mul_nonneg hu hK.le)])⟩

variable {X : Type} {A B C D : MeasurableSpace X} [mX : MeasurableSpace X] {μ : Measure X}

private theorem decoder (ρ : Measure X) [IsProbabilityMeasure ρ] (t : X → ℝ)
    (ht : Measurable t) (r y : ℝ) (k : ℕ)
    (hp : 1 / ((k : ℝ) + 1) ≤ ρ.real {z | t z = y}) :
    y ≤ r ↔ grid (index k (ρ.real {z | t z < y})) ≤ ρ.real {z | t z ≤ r} := by
  have he : ρ.real {z | t z ≤ y} = ρ.real {z | t z < y} + ρ.real {z | t z = y} := by
    have heq : {z | t z ≤ y} = {z | t z < y} ∪ {z | t z = y} :=
      Set.ext fun z => (show t z ≤ y ↔ t z < y ∨ t z = y from le_iff_lt_or_eq)
    rw [heq]
    apply measureReal_union _ (measurableSet_eq_fun ht measurable_const)
    exact Set.disjoint_left.mpr fun _ h1 h2 => ne_of_lt h1 h2
  have ha : ρ.real {z | t z < y} + ρ.real {z | t z = y} ≤ 1 := by
    rw [← he]
    exact measureReal_le_one
  have hi := index_spec k measureReal_nonneg hp ha
  rw [← he] at hi
  constructor
  · intro hy
    exact hi.2.trans (measureReal_mono (fun _ hz => le_trans hz hy))
  · intro hj
    by_contra! h
    exact hi.1.not_ge (hj.trans (measureReal_mono (fun _ hz => lt_of_le_of_lt hz h)))

private def cells {n : ℕ} (μ : Measure X) {f : X → Fin n} (hf : Measurable f) :
    MeasurePartition μ (Fin n) where
  cells i := f ⁻¹' {i}
  measurable _ := hf (measurableSet_singleton _)
  aedisjoint := fun i j hij => Disjoint.aedisjoint (Set.disjoint_left.mpr
    fun x (hi : f x = i) (hj : f x = j) => hij (hi.symm.trans hj))
  cover := Set.eq_univ_iff_forall.mpr fun x => Set.mem_iUnion.mpr ⟨f x, rfl⟩

private theorem cells_le {n : ℕ} {f : X → Fin n} (hf : Measurable f)
    (hd : Measurable[D] f) : generatedSigmaAlgebra μ (cells μ hf) ≤ D :=
  MeasurableSpace.generateFrom_le (by
    rintro _ ⟨i, rfl⟩
    exact hd (measurableSet_singleton i))

private theorem cells_measurable {n : ℕ} {f : X → Fin n} (hf : Measurable f) :
    Measurable[generatedSigmaAlgebra μ (cells μ hf)] f :=
  @measurable_to_countable' (Fin n) X _ _ (generatedSigmaAlgebra μ (cells μ hf)) f
    fun i => measurableSet_generatedSigmaAlgebra_cell (cells μ hf) i

omit mX in
private theorem trace_of_intervals (t : X → ℝ) {E : Set X} (hE : MeasurableSet[C] E)
    (ha : A ≤ C) (ht : ∀ r : ℝ, MeasurableSet[C] ({x | t x ≤ r} ∩ E)) :
    ∀ s, MeasurableSet[A ⊔ MeasurableSpace.comap t (borel ℝ)] s →
      MeasurableSet[C] (s ∩ E) := by
  let v : E → X := Subtype.val
  have him : @Measurable E ℝ (C.comap v) (borel ℝ) (t ∘ v) := by
    apply measurable_of_Iic
    intro r
    refine ⟨_, ht r, ?_⟩
    ext x
    exact and_iff_left x.property
  have hle : (A ⊔ MeasurableSpace.comap t (borel ℝ)).comap v ≤ C.comap v := by
    rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp]
    exact sup_le (MeasurableSpace.comap_mono ha) him.comap_le
  intro s hs
  obtain ⟨u, hu, he⟩ := hle _ (show
    MeasurableSet[(A ⊔ MeasurableSpace.comap t (borel ℝ)).comap v] (v ⁻¹' s) from ⟨s, hs, rfl⟩)
  have hsu : s ∩ E = u ∩ E := by
    ext x
    apply and_congr_left
    intro hx
    exact (Set.ext_iff.mp he ⟨x, hx⟩).symm
  rw [hsu]
  exact hu.inter hE

variable [StandardBorelSpace X] [IsFiniteMeasure μ] {Y : Type}
  [mY : MeasurableSpace Y] [StandardBorelSpace Y]

/-- On the event of a conditional atom of mass at least 1/(k+1),
a single bit and a (k+1)-valued label recover the full label given A. -/
theorem finite_code (hA : A ≤ mX) (l : X → Y) (hl : Measurable l) (k : ℕ) :
    let e := LabelExperiment.ofCondExpKernel (μ := μ) hA l hl
    let E := {x | e.observed x < 1 / ((k : ℝ) + 1)}ᶜ
    ∃ (F : MeasurePartition μ (Fin 2)) (L : MeasurePartition μ (Fin (k+1))),
      let C := generatedSigmaAlgebra μ L ⊔ (generatedSigmaAlgebra μ F ⊔ A)
      C ≤ A ⊔ mY.comap l ∧ MeasurableSet[C] E ∧
        ∀ s, MeasurableSet[A ⊔ mY.comap l] s → MeasurableSet[C] (s ∩ E) := by
  classical
  intro e E
  let D := A ⊔ mY.comap l
  let _ : MeasurableSpace X := mX
  let t := embeddingReal Y ∘ l
  have ht : Measurable t := (measurable_embeddingReal Y).comp hl
  have hD : D ≤ mX := sup_le hA hl.comap_le
  have hAD : A ≤ D := le_sup_left
  have hld : Measurable[D] l := Measurable.of_comap_le le_sup_right
  have htd : Measurable[D] t := (measurable_embeddingReal Y).comp hld
  let κ := (condExpKernel μ A).comap id (measurable_id'' hAD)
  have hE : MeasurableSet[D] E := by
    have hme : Measurable[D] e.observed := by
      have he : @MeasurableSet (X × X) (D.prod mX) {p | l p.2 = l p.1} :=
        measurableSet_eq_fun (hl.comp measurable_snd) (hld.comp measurable_fst)
      exact (Kernel.measurable_kernel_prodMk_left (κ := κ) he).ennreal_toReal
    exact (measurableSet_lt hme measurable_const).compl
  let b : X → Fin 2 := fun x => if x ∈ E then 1 else 0
  have hb : Measurable[D] b := Measurable.ite hE measurable_const measurable_const
  let u : X → ℝ := fun x => (condExpKernel μ A x).real {z | t z < t x}
  have hu : Measurable[D] u := by
    have hu' : @MeasurableSet (X × X) (D.prod mX) {p | t p.2 < t p.1} :=
      measurableSet_lt (ht.comp measurable_snd) (htd.comp measurable_fst)
    exact (Kernel.measurable_kernel_prodMk_left (κ := κ) hu').ennreal_toReal
  let j := index k ∘ u
  have hj : Measurable[D] j := (measurable_index k).comp hu
  let F := cells μ (hb.mono hD le_rfl)
  let L := cells μ (hj.mono hD le_rfl)
  let C := generatedSigmaAlgebra μ L ⊔ (generatedSigmaAlgebra μ F ⊔ A)
  let _ : MeasurableSpace X := mX
  have hAC : A ≤ C := le_sup_of_le_right le_sup_right
  have hFC : generatedSigmaAlgebra μ F ≤ C := le_sup_of_le_right le_sup_left
  have hLC : generatedSigmaAlgebra μ L ≤ C := le_sup_left
  have heC : MeasurableSet[C] E := by
    have heq : E = F.cells 1 := by
      change E = b ⁻¹' {1}
      ext x
      simp [b]
    rw [heq]
    exact hFC _ (measurableSet_generatedSigmaAlgebra_cell F 1)
  refine ⟨F, L, sup_le (cells_le _ hj) (sup_le (cells_le _ hb) hAD), heC, ?_⟩
  have hde : D = A ⊔ MeasurableSpace.comap t (borel ℝ) := by
    unfold t
    rw [← MeasurableSpace.comap_comp, show MeasurableSpace.comap (embeddingReal Y) (borel ℝ) =
      mY from (measurableEmbedding_embeddingReal Y).comap_eq]
  rw [show A ⊔ mY.comap l = A ⊔ MeasurableSpace.comap t (borel ℝ) from hde]
  apply trace_of_intervals t heC hAC
  intro r
  let cdf : X → ℝ := fun x => (condExpKernel μ A x).real {z | t z ≤ r}
  have hc : Measurable[C] cdf :=
    ((condExpKernel μ A).measurable_coe
      (measurableSet_le ht measurable_const)).ennreal_toReal.mono hAC le_rfl
  have hg : Measurable[C] (fun x => grid (j x)) :=
    (measurable_of_countable (@grid k)).comp
      ((cells_measurable (μ := μ) (hj.mono hD le_rfl)).mono hLC le_rfl)
  have eq : {x | t x ≤ r} ∩ E = {x | grid (j x) ≤ cdf x} ∩ E := by
    ext x
    apply and_congr_left
    intro hx
    apply decoder (condExpKernel μ A x) t ht r (t x) k
    have hfib : {z | t z = t x} = {z | l z = l x} :=
      Set.ext fun _ => (measurableEmbedding_embeddingReal Y).injective.eq_iff
    rw [hfib]
    exact not_lt.mp hx
  rw [eq]
  exact (measurableSet_le hg hc).inter heC

end
end InvariantGraphs.Quantile
