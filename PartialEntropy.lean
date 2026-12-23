module

public import InvariantGraphs

/-!
# Partial entropy of increasing subalgebras

If `B ≤ T⁻¹ B`, each finite observation of `T⁻¹ B` costs at most its
partition entropy rate. Finite KS entropy therefore supplies a canonical
real one-step entropy for every such `B`. Generation and countable
generation play no role in the bound or in the existence proof.
-/

@[expose] public section

open MeasureTheory MeasurableSpace Filter ErgodicTheory.Entropy
open InvariantGraphs.ConcreteEntropy

namespace InvariantGraphs.PartialEntropy

variable {X : Type} {B : MeasurableSpace X} [mX : MeasurableSpace X]
    [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X}
    {ι : Type} [Fintype ι] {a : ℝ}

/-- At every block length, the unconditional block entropy pays for the
one-step conditional entropy once per letter. -/
theorem mul_condEntropy_le_ksEntropySeq (hB : B ≤ mX)
    (hinc : B ≤ MeasurableSpace.comap T B) (hT : MeasurePreserving T μ μ)
    (P : MeasurePartition μ ι) (hP : generatedSigmaAlgebra μ P ≤ MeasurableSpace.comap T B)
    (n : ℕ) : (n : ℝ) * condEntropy μ B P.cells ≤ ksEntropySeq T P n := by
  have h : (n : ℝ) * condEntropy μ B P.cells ≤ condKsEntropySeq B T P n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      exact (add_le_add_left ih _).trans (nextA hB hinc hT P hP n)
  rw [condKsEntropySeq_def hT P n] at h
  rw [ksEntropySeq_def hT P n]
  exact h.trans (condEntropy_le hB _)

/-- The entropy rate of any admissible finite observation bounds its cost. -/
theorem condEntropy_le_ksEntropyPartition (hB : B ≤ mX)
    (hinc : B ≤ MeasurableSpace.comap T B) (hT : MeasurePreserving T μ μ)
    (P : MeasurePartition μ ι) (hP : generatedSigmaAlgebra μ P ≤ MeasurableSpace.comap T B) :
    condEntropy μ B P.cells ≤ ksEntropyPartition T P := by
  apply ge_of_tendsto (tendsto_ksEntropySeq hT P)
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [le_div_iff₀ (Nat.cast_pos.mpr hn), mul_comm]
  exact mul_condEntropy_le_ksEntropySeq hB hinc hT P hP n

variable (B) in
/-- The collection in the definition of `ConcreteEntropy.OneStep`. -/
noncomputable def costs (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X) :
    Set ℝ :=
  Set.range fun P : Observation (MeasurableSpace.comap T B) μ => condEntropy μ B P.P.cells

variable (B) in
/-- The real supremum of one-step costs, used under a finite KS bound. -/
noncomputable def value (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X → X) : ℝ := sSup (costs B μ T)

/-- The one-cell partition is always admissible. -/
theorem costs_nonempty : (costs B μ T).Nonempty := by
  have hc : generatedSigmaAlgebra μ (trivialPartition μ) ≤ MeasurableSpace.comap T B := by
    apply generateFrom_le
    rintro _ ⟨_, rfl⟩
    exact MeasurableSet.univ
  exact ⟨_, ⟨1, trivialPartition μ, hc⟩, rfl⟩

theorem cost_le_ksEntropy (hB : B ≤ mX) (hinc : B ≤ MeasurableSpace.comap T B)
    (hT : MeasurePreserving T μ μ) (ha : a ∈ costs B μ T) :
    (a : EReal) ≤ ksEntropy μ T := by
  obtain ⟨P, rfl⟩ := ha
  exact (EReal.coe_le_coe
    (condEntropy_le_ksEntropyPartition hB hinc hT P.P P.coarser)).trans (le_ksEntropy P.P)

/-- A real KS upper bound controls the whole family at once. -/
theorem costs_bounded (hB : B ≤ mX) (hinc : B ≤ MeasurableSpace.comap T B)
    (hT : MeasurePreserving T μ μ) (hfin : ksEntropy μ T ≠ ⊤) :
    (ksEntropy μ T).toReal ∈ upperBounds (costs B μ T) := by
  intro a ha
  apply EReal.coe_le_coe_iff.mp
  rw [EReal.coe_toReal hfin (ne_bot_of_le_ne_bot EReal.zero_ne_bot (ksEntropy_nonneg hT))]
  exact cost_le_ksEntropy hB hinc hT ha

/-- Finite KS entropy gives a real one-step entropy without any generation hypothesis. -/
theorem oneStep_value (hB : B ≤ mX) (hinc : B ≤ MeasurableSpace.comap T B)
    (hT : MeasurePreserving T μ μ) (hfin : ksEntropy μ T ≠ ⊤) :
    OneStep B μ T (value B μ T) :=
  isLUB_csSup costs_nonempty ⟨_, costs_bounded hB hinc hT hfin⟩

theorem existsUnique_oneStep (hB : B ≤ mX) (hinc : B ≤ MeasurableSpace.comap T B)
    (hT : MeasurePreserving T μ μ) (hfin : ksEntropy μ T ≠ ⊤) :
    ∃! a : ℝ, OneStep B μ T a := by
  have hv := oneStep_value hB hinc hT hfin
  exact ⟨_, hv, fun _ ha => IsLUB.unique ha hv⟩

theorem oneStep_nonneg (ha : OneStep B μ T a) : 0 ≤ a := by
  obtain ⟨_, P, rfl⟩ := costs_nonempty (B := B) (μ := μ) (T := T)
  exact condEntropy_nonneg.trans (ha.1 ⟨P, rfl⟩)

/-- Any real one-step entropy is bounded by KS entropy, including when the
latter is infinite. -/
theorem oneStep_le_ksEntropy (hB : B ≤ mX) (hinc : B ≤ MeasurableSpace.comap T B)
    (hT : MeasurePreserving T μ μ) (ha : OneStep B μ T a) :
    (a : EReal) ≤ ksEntropy μ T := by
  by_cases hfin : ksEntropy μ T = ⊤
  · exact hfin.symm ▸ le_top
  have h := EReal.coe_le_coe (ha.2 (costs_bounded hB hinc hT hfin))
  rwa [EReal.coe_toReal hfin (ne_bot_of_le_ne_bot EReal.zero_ne_bot (ksEntropy_nonneg hT))] at h

/-- At a nonterminal level one can define the entropy directly from the
label. Only increase and generation remain in the observation record. -/
theorem observationData (L : Label X) (hT : MeasurePreserving T μ μ)
    (hfin : ksEntropy μ T ≠ ⊤) (hinc : L.alg ≤ MeasurableSpace.comap T L.alg)
    (hgen : mX ≤ eventuallyMeasurableSpace
      (⨆ n : ℕ, MeasurableSpace.comap (T^[n]) L.alg) (ae μ)) :
    ObservationData μ T L (value L.alg μ T) :=
  ⟨hinc, hgen, oneStep_value L.le hinc hT hfin⟩

/-- The one-step condition is equivalent to using the canonical value whenever
the total entropy is finite. -/
theorem oneStep_iff (hB : B ≤ mX) (hinc : B ≤ MeasurableSpace.comap T B)
    (hT : MeasurePreserving T μ μ) (hfin : ksEntropy μ T ≠ ⊤) :
    OneStep B μ T a ↔ a = value B μ T := by
  have hv := oneStep_value hB hinc hT hfin
  exact ⟨fun ha => IsLUB.unique ha hv, fun e => e.symm ▸ hv⟩

/-- When the comparison needs only an upper bound, the finite total entropy
is available for every increasing algebra. -/
theorem stepBound_of_ksEntropy_le (hB : B ≤ mX) (hinc : B ≤ MeasurableSpace.comap T B)
    (hT : MeasurePreserving T μ μ) (ha : ksEntropy μ T ≤ (a : EReal)) :
    StepBound B μ T a := by
  have hfin : ksEntropy μ T ≠ ⊤ := (ha.trans_lt (EReal.coe_lt_top a)).ne
  have hv := oneStep_value hB hinc hT hfin
  have h := EReal.coe_le_coe_iff.mp ((oneStep_le_ksEntropy hB hinc hT hv).trans ha)
  intro ι _ Q hQ
  exact (hv.bound Q hQ).trans h

/-- A terminal target for the comparison lemma. This does not assert that
the label realizes the full KS entropy. -/
theorem target (L : Label X) (hT : MeasurePreserving T μ μ)
    (ha : ksEntropy μ T ≤ (a : EReal)) (hinc : L.alg ≤ MeasurableSpace.comap T L.alg)
    (hgen : mX ≤ eventuallyMeasurableSpace
      (⨆ n : ℕ, MeasurableSpace.comap (T^[n]) L.alg) (ae μ)) :
    Target μ T L a :=
  ⟨hinc, hgen, stepBound_of_ksEntropy_le L.le hinc hT ha⟩

end InvariantGraphs.PartialEntropy
