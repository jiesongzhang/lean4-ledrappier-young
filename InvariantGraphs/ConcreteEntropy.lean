module

public import InvariantGraphs.Coding
public import InvariantGraphs.MaskedKernel
public import InvariantGraphs.Entropy
public import ErgodicTheory.Entropy.Conditional.RefiningLimit
public import ErgodicTheory.Entropy.Conditional.BlockSubadditive
public import ErgodicTheory.Entropy.Conditional.Mono
public import ErgodicTheory.Entropy.Conditional.ChainRuleSigmaAlgebra

@[expose] public section

open MeasureTheory Topology ProbabilityTheory
open Filter (Tendsto atTop Eventually)
open ErgodicTheory.Entropy

namespace InvariantGraphs
namespace ConcreteEntropy
noncomputable section

open MeasurableSpace

variable {Ω : Type} {A B C D : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → Ω}
    {ι κ : Type} [Fintype ι] [Fintype κ]

omit [StandardBorelSpace Ω] [IsProbabilityMeasure μ] in
theorem shifted_le (hA : A ≤ mΩ) (hT : MeasurePreserving T μ μ) (n : ℕ) :
    MeasurableSpace.comap (T^[n]) A ≤ mΩ :=
  (MeasurableSpace.comap_mono hA).trans (hT.iterate n).measurable.comap_le

omit mΩ [StandardBorelSpace Ω] [IsProbabilityMeasure μ] in
theorem shifted_mono (hA : A ≤ MeasurableSpace.comap T A) :
    Monotone (fun n : ℕ => MeasurableSpace.comap (T^[n]) A) := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [Function.iterate_succ', ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hA

/-- Conditional entropy ignores a bijection on the alphabet. -/
theorem reindex (e : ι ≃ κ) (s : ι → Set Ω) (t : κ → Set Ω)
    (hc : ∀ i, t (e i) = s i) : condEntropy μ A s = condEntropy μ A t := by
  rw [condEntropy_def, condEntropy_def]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  simpa only [hc] using Equiv.sum_comp e
    (fun i => Real.negMulLog (@condExpKernel Ω mΩ _ μ _ A x (t i)).toReal)

/-- Revealing an extra finite partition costs at most its conditional entropy. -/
theorem reveal (hA : A ≤ mΩ) (P : MeasurePartition μ ι) (Q : MeasurePartition μ κ) :
    condEntropy μ A P.cells ≤ condEntropy μ A Q.cells +
      condEntropy μ (generatedSigmaAlgebra μ Q ⊔ A) P.cells := by
  rw [← condEntropy_join_eq_sup hA Q P,
    reindex (Equiv.prodComm κ ι) (joinCells Q.cells P.cells) (joinCells P.cells Q.cells)
      (fun _ => Set.inter_comm _ _), condEntropy_join_eq_sup hA P Q]
  exact le_add_of_nonneg_right condEntropy_nonneg

/-- Append a block of length one, retaining the full chain-rule term. -/
theorem append (hA : A ≤ mΩ) (hT : MeasurePreserving T μ μ) (P : MeasurePartition μ ι)
    (n : ℕ) :
    condKsEntropySeq A T P (n+1) = condKsEntropySeq A T P n +
      condEntropy μ (generatedSigmaAlgebra μ (ksJoin hT P n) ⊔ A)
        ((ksJoin hT P 1).pulledBack (hT.iterate n)).cells := by
  rw [condKsEntropySeq_def hT P n, ← condEntropy_join_eq_sup hA]
  symm
  apply reindex (Fin.appendEquiv n 1)
  rintro ⟨f, g⟩
  exact ksJoinCells_append P.cells T n 1 f g

/-- The lower chain-rule bound when P coarsens the first refinement of A. -/
theorem nextA (hA : A ≤ mΩ) (hAinc : A ≤ MeasurableSpace.comap T A)
    (hT : MeasurePreserving T μ μ) (P : MeasurePartition μ ι)
    (hP : generatedSigmaAlgebra μ P ≤ MeasurableSpace.comap T A) (n : ℕ) :
    condKsEntropySeq A T P n + condEntropy μ A P.cells ≤ condKsEntropySeq A T P (n+1) := by
  have hm := shifted_mono hAinc
  have hs : generatedSigmaAlgebra μ (ksJoin hT P n) ⊔ A ≤ MeasurableSpace.comap (T^[n]) A := by
    refine sup_le (generateFrom_le ?_) ?_
    · rintro _ ⟨f, rfl⟩
      rw [ksJoin_cells, ksJoinCells_apply]
      refine MeasurableSet.iInter fun j => ?_
      apply hm (show (j : ℕ) + 1 ≤ n from j.isLt)
      change MeasurableSet[MeasurableSpace.comap (T^[(j : ℕ) + 1]) A] _
      rw [Function.iterate_succ', ← MeasurableSpace.comap_comp]
      exact ⟨P.cells (f j), hP _ (measurableSet_generatedSigmaAlgebra_cell P (f j)), rfl⟩
    · simpa only [Function.iterate_zero, MeasurableSpace.comap_id] using hm (Nat.zero_le n)
  rw [append hA hT P n]
  refine add_le_add le_rfl (le_trans ?_ (condEntropy_mono_of_le hs (shifted_le hA hT n) _))
  rw [MeasurePartition.pulledBack_cells, condEntropy_comap_pullback hA hT n]
  exact (condKsEntropySeq_one A T P).symm.le

/-- The martingale limit needs generation only modulo null sets. -/
theorem generated (hB : B ≤ mΩ) (hBinc : B ≤ MeasurableSpace.comap T B)
    (hT : MeasurePreserving T μ μ)
    (hgen : mΩ ≤ eventuallyMeasurableSpace (⨆ s : ℕ, MeasurableSpace.comap (T^[s]) B) (ae μ))
    (P : MeasurePartition μ ι) :
    Tendsto (fun s : ℕ => condEntropy μ (MeasurableSpace.comap (T^[s]) B) P.cells) atTop (𝓝 0) := by
  let _ := P.index_nonempty
  have hl := shifted_le hB hT
  have hz := condEntropy_eq_zero_of_ae_measurable (iSup_le hl) P
    (fun i => hgen _ (P.measurable i))
  simpa only [hz] using condEntropy_tendsto_iSup _ (shifted_mono hBinc) hl P

variable (B) in
/-- An upper bound for the conditional entropy of all finite observations of
the next B-algebra. No entropy estimates for words are included. -/
def StepBound (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Ω → Ω)
    (b : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (Q : MeasurePartition μ ι),
    generatedSigmaAlgebra μ Q ≤ MeasurableSpace.comap T B → condEntropy μ B Q.cells ≤ b

/-- Approximating the first refinement by finite partitions and taking a
martingale limit pays at most one B-step, at any time j. -/
theorem revealStep (hB : B ≤ mΩ) (hT : MeasurePreserving T μ μ) (hcg : @CountablyGenerated Ω B)
    {b : ℝ} (hbound : StepBound B μ T b)
    (P : MeasurePartition μ ι) (j : ℕ) :
    condEntropy μ (MeasurableSpace.comap (T^[j]) B) P.cells ≤
      b + condEntropy μ (MeasurableSpace.comap (T^[j+1]) B) P.cells := by
  let _ := P.index_nonempty
  have hF : (MeasurableSpace.comap T B) ≤ mΩ := (MeasurableSpace.comap_mono hB).trans hT.measurable.comap_le
  let cg : @CountablyGenerated Ω (MeasurableSpace.comap T B) := @CountablyGenerated.comap Ω Ω B hcg T
  let cells := @countablePartition Ω (MeasurableSpace.comap T B) cg
  let G := fun n => MeasurableSpace.comap (T^[j]) (generateFrom (cells n))
  have Gmono : Monotone G := monotone_nat_of_le_succ fun n =>
    MeasurableSpace.comap_mono (@generateFrom_countablePartition_le_succ Ω (MeasurableSpace.comap T B) cg n)
  have Gle : ∀ n, G n ≤ mΩ := fun n =>
    (MeasurableSpace.comap_mono (@generateFrom_countablePartition_le Ω (MeasurableSpace.comap T B) cg n)).trans
      (shifted_le hF hT j)
  have Gsup : (⨆ n, G n) = MeasurableSpace.comap (T^[j+1]) B := by
    dsimp only [G, cells]
    rw [← MeasurableSpace.comap_iSup, iSup_generateFrom,
      @generateFrom_iUnion_countablePartition Ω (MeasurableSpace.comap T B) cg, Function.iterate_succ',
      ← MeasurableSpace.comap_comp]
  have hlim := condEntropy_tendsto_iSup G Gmono Gle P
  rw [Gsup] at hlim
  refine ge_of_tendsto' ((tendsto_const_nhds (x := b)).add hlim) fun n => ?_
  let _ : Fintype ↥(cells n) := (@finite_countablePartition Ω (MeasurableSpace.comap T B) cg n).fintype
  let Q : MeasurePartition μ ↥(cells n) := {
    cells := Subtype.val
    measurable := fun s => hF _ (@measurableSet_countablePartition Ω (MeasurableSpace.comap T B) cg n _ s.2)
    aedisjoint := fun s t h => (@disjoint_countablePartition Ω (MeasurableSpace.comap T B) cg n _ _
      s.2 t.2 (Subtype.coe_injective.ne h)).aedisjoint
    cover := by
      rw [Set.eq_univ_iff_forall]
      intro x
      have hx : x ∈ ⋃₀ cells n := by
        rw [@sUnion_countablePartition Ω (MeasurableSpace.comap T B) cg n]
        exact Set.mem_univ x
      obtain ⟨s, hs, hxs⟩ := Set.mem_sUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨⟨s, hs⟩, hxs⟩ }
  have hQ : generatedSigmaAlgebra μ Q = generateFrom (cells n) := by
    unfold generatedSigmaAlgebra
    rw [show Set.range Q.cells = cells n from Subtype.range_val]
  refine (reveal (shifted_le hB hT j) P (Q.pulledBack (hT.iterate j))).trans (add_le_add ?_ ?_)
  · rw [MeasurePartition.pulledBack_cells, condEntropy_comap_pullback hB hT j]
    exact hbound Q (hQ.le.trans (@generateFrom_countablePartition_le Ω (MeasurableSpace.comap T B) cg n))
  · rw [comap_generatedSigmaAlgebra_pulledBack, hQ]
    exact condEntropy_mono_of_le le_sup_left (sup_le (Gle n) (shifted_le hB hT j)) P

theorem revealLong (hB : B ≤ mΩ) (hT : MeasurePreserving T μ μ) (hcg : @CountablyGenerated Ω B)
    {b : ℝ} (hbound : StepBound B μ T b)
    (P : MeasurePartition μ ι) (n : ℕ) :
    condEntropy μ B P.cells ≤
      n * b + condEntropy μ (MeasurableSpace.comap (T^[n]) B) P.cells := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, add_assoc]
    exact ih.trans (add_le_add le_rfl (revealStep hB hT hcg hbound P n))

/-- A conditional n-name is bounded by the sum of the individual
conditional letter entropies, without invariance of the conditioning. -/
theorem letters (hC : C ≤ mΩ) (hT : MeasurePreserving T μ μ) (P : MeasurePartition μ ι)
    (n : ℕ) :
    condKsEntropySeq C T P n ≤ ∑ j ∈ Finset.range n,
      condEntropy μ C ((ksJoin hT P 1).pulledBack (hT.iterate j)).cells := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact (condEntropy_ksJoin_append_le hC hT P n 1).trans (add_le_add ih le_rfl)

/-- After a longer refinement, each letter costs at most the initial
letter conditioned on the additional s steps. -/
theorem eachLetter (hB : B ≤ mΩ) (hBinc : B ≤ MeasurableSpace.comap T B)
    (hT : MeasurePreserving T μ μ) (P : MeasurePartition μ ι) (s n j : ℕ) (hj : j < n) :
    condEntropy μ (MeasurableSpace.comap (T^[n+s]) B)
      ((ksJoin hT P 1).pulledBack (hT.iterate j)).cells ≤
    condEntropy μ (MeasurableSpace.comap (T^[s]) B) P.cells := by
  have hs : MeasurableSpace.comap (T^[j]) (MeasurableSpace.comap (T^[s]) B) ≤
      MeasurableSpace.comap (T^[n+s]) B := by
    rw [MeasurableSpace.comap_comp, ← Function.iterate_add]
    exact shifted_mono hBinc (show s + j ≤ n + s by omega)
  refine (condEntropy_mono_of_le hs (shifted_le hB hT _) _).trans ?_
  rw [MeasurePartition.pulledBack_cells, condEntropy_comap_pullback (shifted_le hB hT s) hT j]
  exact (condKsEntropySeq_one _ T P).le

variable (A B) in
/-- Encoding the likely B-label conditional on A. The joint information of
the flag and the short label agrees with A ⊔ B on the good event. -/
structure Code (e : LabelExperiment μ) (k : ℕ) where
  flag : MeasurePartition μ (Fin 2)
  label : MeasurePartition μ (Fin (k+1))
  le : generatedSigmaAlgebra μ label ⊔ (generatedSigmaAlgebra μ flag ⊔ A) ≤ A ⊔ B
  good : MeasurableSet[generatedSigmaAlgebra μ label ⊔ (generatedSigmaAlgebra μ flag ⊔ A)]
    {x | e.observed x < 1 / ((k : ℝ)+1)}ᶜ
  trace : ∀ s, MeasurableSet[A ⊔ B] s →
    MeasurableSet[generatedSigmaAlgebra μ label ⊔ (generatedSigmaAlgebra μ flag ⊔ A)]
      (s ∩ {x | e.observed x < 1 / ((k : ℝ)+1)}ᶜ)

variable (C) in
/-- The pointwise Shannon entropy of a conditional partition law. -/
def cost (P : MeasurePartition μ ι) (x : Ω) : ℝ :=
  ∑ i, Real.negMulLog (@condExpKernel Ω mΩ _ μ _ C x (P.cells i)).toReal

theorem cost_integrable (hC : C ≤ mΩ) (P : MeasurePartition μ ι) :
    Integrable (cost C P) μ := integrable_condEntropy_integrand hC P.cells P.measurable

theorem cost_event (hCD : C ≤ D) (hD : D ≤ mΩ) {E : Set Ω}
    (hE : MeasurableSet[C] E) (htrace : ∀ t, MeasurableSet[D] t → MeasurableSet[C] (t ∩ E))
    (P : MeasurePartition μ ι) :
    (∫ x in E, cost C P x ∂μ) = ∫ x in E, cost D P x ∂μ := by
  apply integral_congr_ae
  apply (ae_restrict_iff' (hD _ (hCD _ hE))).mpr
  have h := ae_all_iff.mpr fun i => condExpKernel_agree_on (μ := μ) hCD hD hE htrace
    (P.cells i) (P.measurable i)
  filter_upwards [h] with x hx hxE
  exact Finset.sum_congr rfl fun i _ => congrArg Real.negMulLog (hx i hxE)

theorem cost_event_le (hC : C ≤ mΩ) (E : Set Ω) (P : MeasurePartition μ ι) :
    (∫ x in E, cost C P x ∂μ) ≤ μ.real E * Real.log (Fintype.card ι) := by
  let _ := P.index_nonempty
  have h : cost C P ≤ᵐ[μ] fun _ => Real.log (Fintype.card ι) := by
    filter_upwards [condExpKernel_sum_toReal_measure_eq_one hC P] with x hx
    exact entropy_le_log_card (μ := @condExpKernel Ω mΩ _ μ _ C x) P.cells hx
  have hl := setIntegral_mono_ae (s := E) (cost_integrable hC P).integrableOn
    (integrable_const _).integrableOn h
  rwa [setIntegral_const, smul_eq_mul] at hl

variable {e : LabelExperiment μ} {k : ℕ}

/-- All costs in the finite splitting estimate come from the code,
conditional entropy and restriction to events. The label is paid for
globally, even when it is not needed on the exceptional event. -/
def Code.split (L : Code A B e k) (hA : A ≤ mΩ) (hB : B ≤ mΩ)
    (hT : MeasurePreserving T μ μ) (P : MeasurePartition μ ι) (n : ℕ) :
    NameSplit (condKsEntropySeq A T P n) (condKsEntropySeq B T P n) e k n (Fintype.card ι) := by
  let R := ksJoin hT P n
  let bad := {x | e.observed x < 1 / ((k : ℝ) + 1)}
  have hD := sup_le hA hB
  have hC := L.le.trans hD
  have hflag := sup_le (generatedSigmaAlgebra_le L.flag) hA
  let charge := condEntropy μ (generatedSigmaAlgebra μ L.flag ⊔ A) L.label.cells
  let good := ∫ x in badᶜ, cost (A ⊔ B) R x ∂μ
  refine {
    flagCost := condEntropy μ A L.flag.cells
    goodCost := charge + good
    badCost := ∫ x in bad,
      cost (generatedSigmaAlgebra μ L.label ⊔ (generatedSigmaAlgebra μ L.flag ⊔ A)) R x ∂μ
    labelCost := charge
    jointGood := good
    joint := condEntropy μ (A ⊔ B) R.cells
    recordEvent := ?_
    binary := ?_
    recordLabel := le_rfl
    labelBound := ?_
    good_le_joint := ?_
    conditioning := condEntropy_mono_of_le le_sup_right hD R
    nameBound := ?_ }
  · refine (reveal hA R L.flag).trans ?_
    rw [add_assoc]
    refine add_le_add le_rfl ((reveal hflag R L.label).trans ?_)
    rw [add_assoc]
    refine add_le_add le_rfl ?_
    unfold good
    rw [← cost_event L.le hD L.good L.trace R]
    have hex := integral_add_compl (hC _ L.good) (cost_integrable hC R)
    rw [compl_compl] at hex
    exact hex.symm.le
  · simpa only [Fintype.card_fin, Nat.cast_ofNat] using condEntropy_le_log_card hA L.flag
  · intro _
    simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] using
      condEntropy_le_log_card hflag L.label
  · exact setIntegral_le_integral (cost_integrable hD R)
      (Eventually.of_forall fun x => negMulLog_condExpKernel_sum_nonneg R.cells x)
  · refine (cost_event_le hC bad R).trans ?_
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, mul_left_comm]
    exact le_rfl

variable (C) in
/-- Finite observations of the first refinement of A. -/
structure Observation (μ : Measure Ω) where
  n : ℕ
  P : MeasurePartition μ (Fin n)
  coarser : generatedSigmaAlgebra μ P ≤ C

variable (A B) in
/-- Concrete data for the conditional entropy comparison. Only B needs
to generate, and hB can be any upper bound on its one-step entropy. -/
structure Data (μ : Measure Ω) [IsProbabilityMeasure μ] (hA hB : ℝ)
    (T : Ω → Ω) (e : LabelExperiment μ) where
  mp : MeasurePreserving T μ μ
  leA : A ≤ mΩ
  leB : B ≤ mΩ
  incA : A ≤ MeasurableSpace.comap T A
  incB : B ≤ MeasurableSpace.comap T B
  countB : @CountablyGenerated Ω B
  genB : mΩ ≤ eventuallyMeasurableSpace (⨆ s : ℕ, MeasurableSpace.comap (T^[s]) B) (ae μ)
  base : IsLUB (Set.range (fun P : Observation (MeasurableSpace.comap T A) μ =>
    condEntropy μ A P.P.cells)) hA
  bound : StepBound B μ T hB
  code : ∀ k, Code A B e k


variable {hA hB : ℝ}

/-- Construct all finite-word proof fields from actual conditional
entropies and the increasing σ-algebras. -/
def Data.toEntropyInputs (H : Data A B μ hA hB T e) : EntropyInputs μ hA hB where
  exp := e
  Part := Observation (MeasurableSpace.comap T A) μ
  alphabet := fun P => Fintype.card (Fin P.n)
  letter := fun P => condEntropy μ A P.P.cells
  coarsenings := H.base
  namesA := fun P => condKsEntropySeq A T P.P
  namesB := fun P => condKsEntropySeq B T P.P
  emptyA := fun _ => condEntropy_nonneg
  nextA := fun P => nextA H.leA H.incA H.mp P.P P.coarser
  split := fun P k => (H.code k).split H.leA H.leB H.mp P.P
  residual := fun P s => condEntropy μ (MeasurableSpace.comap (T^[s]) B) P.P.cells
  generated := fun P => generated H.leB H.incB H.mp H.genB P.P
  remaining := fun P s n j =>
    condEntropy μ (MeasurableSpace.comap (T^[n+s]) B)
      ((ksJoin H.mp P.P 1).pulledBack (H.mp.iterate j)).cells
  revealB := by
    intro P s n
    have h := revealLong H.leB H.mp H.countB H.bound (ksJoin H.mp P.P n) (n+s)
    rw [Nat.cast_add] at h
    exact h.trans (add_le_add le_rfl (letters (shifted_le H.leB H.mp (n+s)) H.mp P.P n))
  eachLetter := fun P s n j => eachLetter H.leB H.incB H.mp P.P s n j

/-- Lemma 3.1 for a measure-preserving map, with a measurable finite
code for each truncation. No estimates of conditional word entropies
are taken as inputs. -/
theorem Data.compare (H : Data A B μ hA hB T e) (hp : ∀ᵐ x ∂μ, 0 < e.observed x) :
    hA ≤ hB :=
  lemma_3_1 H.toEntropyInputs hp


variable {Y : Type} [mY : MeasurableSpace Y] [StandardBorelSpace Y]

/-- A measurable standard Borel B-label provides the finite code via
quantiles of its conditional law given A. -/
def Code.ofKernel (hA : A ≤ mΩ) (l : Ω → Y) (hl : Measurable l) (k : ℕ) :
    Code A (mY.comap l) (LabelExperiment.ofCondExpKernel (μ := μ) hA l hl) k :=
  Classical.choice (by
    obtain ⟨F, L, hle, hE, htrace⟩ := Quantile.finite_code (μ := μ) hA l hl k
    exact ⟨⟨F, L, hle, hE, htrace⟩⟩)

variable (A) in
/-- Entropy of the next refinement, defined as a real supremum over
finite observations. Existence of such a real number expresses finiteness. -/
def OneStep (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Ω → Ω) (a : ℝ) : Prop :=
  IsLUB (Set.range (fun P : Observation (MeasurableSpace.comap T A) μ =>
    condEntropy μ A P.P.cells)) a

theorem OneStep.bound (h : OneStep B μ T hB) : StepBound B μ T hB := by
  intro ι _ Q hQ
  let e := (Fintype.equivFin ι).symm
  let obs : Observation (MeasurableSpace.comap T B) μ :=
    ⟨Fintype.card ι, Q.reindex e, (generatedSigmaAlgebra_reindex Q e).le.trans hQ⟩
  exact (reindex e (Q.reindex e).cells Q.cells (fun _ => rfl)).symm.le.trans
    (h.1 ⟨obs, rfl⟩)

/-- For standard Borel labels only monotonicity, generation and the
two one-step entropy identifications remain, besides measure preservation. -/
def Data.ofKernel (hA' : A ≤ mΩ) (l : Ω → Y) (hl : Measurable l)
    (hT : MeasurePreserving T μ μ)
    (hincA : A ≤ MeasurableSpace.comap T A)
    (hincB : mY.comap l ≤ MeasurableSpace.comap T (mY.comap l))
    (hg : mΩ ≤ eventuallyMeasurableSpace
      (⨆ s : ℕ, MeasurableSpace.comap (T^[s]) (mY.comap l)) (ae μ))
    (ha : OneStep A μ T hA) (hb : OneStep (mY.comap l) μ T hB) :
    Data A (mY.comap l) μ hA hB T (LabelExperiment.ofCondExpKernel hA' l hl) where
  mp := hT
  leA := hA'
  leB := hl.comap_le
  incA := hincA
  incB := hincB
  countB := CountablyGenerated.comap l
  genB := hg
  base := ha
  bound := hb.bound
  code := Code.ofKernel hA' l hl

/-- Partial entropy comparison for increasing subalgebras and a Borel
label. For the A-algebra generation is unnecessary. -/
theorem compare_of_positive (hA' : A ≤ mΩ) (l : Ω → Y) (hl : Measurable l)
    (hT : MeasurePreserving T μ μ)
    (hincA : A ≤ MeasurableSpace.comap T A)
    (hincB : mY.comap l ≤ MeasurableSpace.comap T (mY.comap l))
    (hg : mΩ ≤ eventuallyMeasurableSpace
      (⨆ s : ℕ, MeasurableSpace.comap (T^[s]) (mY.comap l)) (ae μ))
    (ha : OneStep A μ T hA) (hb : OneStep (mY.comap l) μ T hB)
    (hp : ∀ᵐ x ∂μ, 0 < (condExpKernel μ A x).real {z | l z = l x}) :
    hA ≤ hB :=
  (Data.ofKernel hA' l hl hT hincA hincB hg ha hb).compare hp

end
end ConcreteEntropy
end InvariantGraphs
