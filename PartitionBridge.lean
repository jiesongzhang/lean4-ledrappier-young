import InvariantGraphs
import SmoothDynamics.Subordinate
import SmoothDynamics.PesinBlocks
import ErgodicTheory.Ergodic.Birkhoff

/-!
# Concrete partition and regularity inputs for the graph problem

A finite next observation computes the one-step supremum exactly.
In a uniformly contracting backward Bowen neighborhood, a finite past
partition supplies the entire ObservationData record and subordination.
This is a full unstable partition result. Faster proper subflags require
their own observations and geometry.
-/

open MeasureTheory MeasurableSpace ErgodicTheory.Entropy SmoothDynamics
open InvariantGraphs.ConcreteEntropy
open scoped ENNReal

namespace InvariantGraphs.PartitionBridge

variable {X : Type} {A : MeasurableSpace X} [mX : MeasurableSpace X] [StandardBorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ X}
  {Y : Type} [mY : MeasurableSpace Y] [Fintype Y] [StandardBorelSpace Y]

omit mY [StandardBorelSpace Y] in
/-- Any finite partition resolving the next refinement attains the supremum.
This also applies when its cells are identified only modulo null sets. -/
theorem step_of_partition {f : X → X} (hA : A ≤ mX)
    (P : MeasurePartition μ Y) (hle : generatedSigmaAlgebra μ P ≤ A.comap f)
    (hfull : A.comap f ≤ eventuallyMeasurableSpace (generatedSigmaAlgebra μ P ⊔ A) (ae μ)) :
    OneStep A μ f (condEntropy μ A P.cells) := by
  constructor
  · rintro _ ⟨Q, rfl⟩
    have h := reveal hA Q.P P
    have he := condEntropy_eq_zero_of_ae_measurable (sup_le (generatedSigmaAlgebra_le P) hA)
      Q.P fun i => hfull _ (Q.coarser _ (measurableSet_generatedSigmaAlgebra_cell Q.P i))
    rw [he, add_zero] at h
    exact h
  · intro b hb
    let e := (Fintype.equivFin Y).symm
    let Q : Observation (A.comap f) μ :=
      ⟨Fintype.card Y, P.reindex e, (generatedSigmaAlgebra_reindex P e).le.trans hle⟩
    exact (reindex e (P.reindex e).cells P.cells (fun _ => rfl)).symm.le.trans
      (hb ⟨Q, rfl⟩)

/-- The actual finite partition by a symbol. -/
def symbol (μ : Measure X) {b : X → Y} (hb : Measurable b) : MeasurePartition μ Y where
  cells i := b ⁻¹' {i}
  measurable _ := hb (measurableSet_singleton _)
  aedisjoint := fun i j hij => Disjoint.aedisjoint (Set.disjoint_left.mpr
    fun x (hi : b x = i) (hj : b x = j) => hij (hi.symm.trans hj))
  cover := Set.eq_univ_iff_forall.mpr fun x => Set.mem_iUnion.mpr ⟨b x, rfl⟩

omit [StandardBorelSpace X] [IsProbabilityMeasure μ] in
theorem symbol_alg {b : X → Y} (hb : Measurable b) :
    generatedSigmaAlgebra μ (symbol μ hb) = mY.comap b := by
  refine le_antisymm (MeasurableSpace.generateFrom_le ?_) ?_
  · rintro _ ⟨i, rfl⟩
    exact ⟨{i}, measurableSet_singleton _, rfl⟩
  · exact (@measurable_to_countable' Y X _ _ (generatedSigmaAlgebra μ (symbol μ hb)) b
      fun i => measurableSet_generatedSigmaAlgebra_cell (symbol μ hb) i).comap_le

open Subordinate

def pastLabel (T : X ≃ X) {a : X → Y} (hi : Measurable T.symm) (ha : Measurable a) :
    Label X :=
  ⟨ℕ → Y, inferInstance, inferInstance, past T a, measurable_past hi ha⟩

/-- This is a conditional entropy of a single finite observation. -/
noncomputable def pastEntropy (μ : Measure X) [IsProbabilityMeasure μ] {a : X → Y}
    (hT : Measurable T) (ha : Measurable a) : ℝ :=
  condEntropy μ (pastAlg T a) (symbol μ (ha.comp hT)).cells

theorem past_step {a : X → Y} (hT : Measurable T) (hi : Measurable T.symm)
    (ha : Measurable a) : OneStep (pastAlg T a) μ T (pastEntropy μ hT ha) := by
  refine step_of_partition (measurable_past hi ha).comap_le (symbol μ (ha.comp hT)) ?_ ?_
  · rw [refinement, symbol_alg]
    exact le_sup_left
  · rw [refinement, symbol_alg]
    exact le_eventuallyMeasurableSpace

/-- Generation on a conull set is enough. -/
theorem past_observation {a : X → Y} (hT : Measurable T) (hi : Measurable T.symm)
    (ha : Measurable a) {s : Set X} (hs : MeasurableSet s) (hfull : ∀ᵐ x ∂μ, x ∈ s)
    (hsep : Set.InjOn (fun x (n : ℕ) => past T a (T^[n] x)) s) :
    ObservationData μ T (pastLabel T hi ha) (pastEntropy μ hT ha) :=
  ⟨increasing T a, generating_of_injOn hT (measurable_past hi ha) hs hfull hsep,
    past_step hT hi ha⟩

/-- An entire observation record with both geometric inclusions. -/
theorem exists_observation [MetricSpace X] [CompactSpace X] [BorelSpace X]
    (hT : MeasurePreserving T μ μ) (hi : Measurable T.symm)
    {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) (hlt : ρ < 1) (hc : ContractsPast T ε ρ) :
    ∃ k : ℕ, ∃ a : X → Fin k → Bool, ∃ ha : Measurable a,
      ObservationData μ T (pastLabel T hi ha) (pastEntropy μ hT.measurable ha) ∧
      LocallySubordinate μ T ε ρ (past T a) := by
  let e : X ≃ᵐ X := ⟨T, hT.measurable, hi⟩
  have hi' : MeasurePreserving T.symm μ μ := MeasurePreserving.symm e hT
  obtain ⟨k, a, ha, _, hinc, hgen, hloc⟩ := exists_subordinate hT.measurable hi' hε hρ hlt hc
  exact ⟨k, a, ha, ⟨hinc, hgen, past_step hT.measurable hi ha⟩, hloc⟩

open PesinBlocks Filter

omit [StandardBorelSpace X] [IsProbabilityMeasure μ] in
theorem regular_of_integrable {e : X ≃ᵐ X} {c : X → ℝ} {ε : ℝ}
    (hT : MeasurePreserving e μ μ) (hc : Integrable c μ) (hε : 0 < ε) :
    ∀ᵐ x ∂μ, Regular e c ε x := by
  filter_upwards [ErgodicTheory.ae_tendsto_orbit_div_atTop_zero hT hc,
    ErgodicTheory.ae_tendsto_orbit_div_atTop_zero (MeasurePreserving.symm e hT) hc]
    with x hf hb using regular_of_sublinear hε hf hb

omit [StandardBorelSpace X] in
/-- An integrable log-cost is sufficient for uniform two-sided blocks with
visits in both time directions. -/
theorem recurrent_of_integrable {e : X ≃ᵐ X} {c : X → ℝ} {ε : ℝ}
    {S : Set X} {a : ℝ≥0∞} {ρ : X → ℝ≥0∞}
    (hT : Ergodic e μ) (hS : MeasurableSet S) (ha : a < μ S) (hc : Measurable c)
    (hint : Integrable c μ) (hε : 0 < ε) (hρ : Measurable ρ)
    (hpos : ∀ᵐ x ∂μ, x ∈ S → 0 < ρ x) :
    ∃ B : Set X, MeasurableSet B ∧ B ⊆ S ∧ a < μ B ∧
      (∀ᵐ x ∂μ, (∃ᶠ n : ℕ in atTop, e^[n] x ∈ B) ∧
        (∃ᶠ n : ℕ in atTop, e.symm^[n] x ∈ B)) ∧
      ∃ C : ℝ, 0 < C ∧ ∃ r : ℝ≥0∞, 0 < r ∧ r < ∞ ∧
        ∀ x ∈ B, r ≤ ρ x ∧ ∀ j : ℤ, c (PesinBlocks.orbit e j x) ≤ C + ε * |(j : ℝ)| :=
  exists_recurrent_block hT hS ha hc hρ hpos (regular_of_integrable hT.toMeasurePreserving hint hε)

end InvariantGraphs.PartitionBridge
