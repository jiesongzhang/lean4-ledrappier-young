import PartitionBridge
import PartialEntropy
import ErgodicTheory.Entropy.KolmogorovSinai.CondBound

/-!
# A full entropy endpoint from a finite past name

An observation recording the present and all past symbols realizes KS entropy
whenever its forward shifts generate modulo null sets. First approximate the
past at each fixed future time by finite windows. Their entropy rate is at
most the cost of the incoming symbol given that window. Then send the future
time to infinity to remove the residual conditional entropy.
-/

open MeasureTheory MeasurableSpace ErgodicTheory.Entropy Filter Topology
open SmoothDynamics.Subordinate InvariantGraphs.ConcreteEntropy
open InvariantGraphs.PartitionBridge

namespace InvariantGraphs.Terminal

variable {X : Type} [mX : MeasurableSpace X] [StandardBorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X}
  {ι κ : Type} [Fintype ι] [Fintype κ]

/-- If the new symbol and the old state determine the next state, the
entropy of a state block increases by at most the cost of the new symbol. -/
theorem increment_le (hf : MeasurePreserving f μ μ)
    (P : MeasurePartition μ ι) (R : MeasurePartition μ κ)
    (h : (generatedSigmaAlgebra μ P).comap f ≤
      generatedSigmaAlgebra μ R ⊔ generatedSigmaAlgebra μ P) (n : ℕ) :
    ksEntropySeq f P (n + 1 + 1) ≤ ksEntropySeq f P (n + 1) +
      condEntropy μ (generatedSigmaAlgebra μ P) R.cells := by
  let W := ksJoin hf P (n + 1)
  let Z := (ksJoin hf P 1).pulledBack (hf.iterate (n + 1))
  let S := R.pulledBack (hf.iterate n)
  have hlast : MeasurableSpace.comap f^[n] (generatedSigmaAlgebra μ P) ≤
      generatedSigmaAlgebra μ W := by
    simpa only [generatedSigmaAlgebra_ksJoin_one] using
      comap_iterate_generatedSigmaAlgebra_ksJoin_le hf P n 1
  have hz : generatedSigmaAlgebra μ Z ≤
      generatedSigmaAlgebra μ S ⊔ generatedSigmaAlgebra μ W := by
    unfold Z S
    rw [comap_generatedSigmaAlgebra_pulledBack, generatedSigmaAlgebra_ksJoin_one,
      comap_generatedSigmaAlgebra_pulledBack, Function.iterate_succ', ← MeasurableSpace.comap_comp]
    apply (MeasurableSpace.comap_mono h).trans
    rw [MeasurableSpace.comap_sup]
    exact sup_le_sup le_rfl hlast
  have hzero := condEntropy_eq_zero_of_ae_measurable
    (sup_le (generatedSigmaAlgebra_le S) (generatedSigmaAlgebra_le W)) Z
    (fun i => le_eventuallyMeasurableSpace _ (hz _ (measurableSet_generatedSigmaAlgebra_cell Z i)))
  rw [← condKsEntropySeq_bot hf, ConcreteEntropy.append bot_le hf, condKsEntropySeq_bot hf,
    sup_bot_eq]
  have hr := reveal (generatedSigmaAlgebra_le W) Z S
  rw [hzero, add_zero] at hr
  refine add_le_add le_rfl (hr.trans ((condEntropy_mono_of_le hlast
    (generatedSigmaAlgebra_le W) S).trans ?_))
  exact (condEntropy_comap_pullback (generatedSigmaAlgebra_le P) hf n R).le

/-- The initial state has asymptotically negligible cost. -/
theorem rate_le (hf : MeasurePreserving f μ μ)
    (P : MeasurePartition μ ι) (R : MeasurePartition μ κ)
    (h : (generatedSigmaAlgebra μ P).comap f ≤
      generatedSigmaAlgebra μ R ⊔ generatedSigmaAlgebra μ P) :
    ksEntropyPartition f P ≤ condEntropy μ (generatedSigmaAlgebra μ P) R.cells := by
  let c := condEntropy μ (generatedSigmaAlgebra μ P) R.cells
  have hc : 0 ≤ c := condEntropy_nonneg
  have hblock (n : ℕ) : ksEntropySeq f P n ≤ entropy μ P.cells + n * c := by
    induction n with
    | zero =>
      rw [ksEntropySeq_zero, Nat.cast_zero, zero_mul, add_zero, ← ksEntropySeq_one f]
      exact ksEntropySeq_nonneg _ _ _
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      cases n with
      | zero => simpa only [Nat.zero_add, ksEntropySeq_one, Nat.cast_zero, zero_mul, add_zero]
          using le_add_of_nonneg_right (a := entropy μ P.cells) hc
      | succ n => exact (increment_le hf P R h n).trans (add_le_add ih le_rfl)
  have ht := ((tendsto_const_nhds (x := entropy μ P.cells)).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))).add_const c
  rw [zero_add] at ht
  apply le_of_tendsto_of_tendsto (tendsto_ksEntropySeq hf P) ht
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hb := div_le_div_of_nonneg_right (hblock n) hpos.le
  rwa [add_div, mul_div_cancel_left₀ _ hpos.ne'] at hb

/-- Compare an arbitrary partition with the state observed at time `s`. A
joint shift of the state and the incoming symbol preserves their cost. -/
theorem shifted_bound (hf : MeasurePreserving f μ μ)
    (P : MeasurePartition μ ι) (R : MeasurePartition μ κ)
    (h : (generatedSigmaAlgebra μ P).comap f ≤
      generatedSigmaAlgebra μ R ⊔ generatedSigmaAlgebra μ P)
    {δ : Type} [Fintype δ] (Q : MeasurePartition μ δ) (s : ℕ) :
    ksEntropyPartition f Q ≤ condEntropy μ (generatedSigmaAlgebra μ P) R.cells +
      condEntropy μ (MeasurableSpace.comap f^[s] (generatedSigmaAlgebra μ P)) Q.cells := by
  let P' := P.pulledBack (hf.iterate s)
  let R' := R.pulledBack (hf.iterate s)
  have h' : (generatedSigmaAlgebra μ P').comap f ≤
      generatedSigmaAlgebra μ R' ⊔ generatedSigmaAlgebra μ P' := by
    unfold P' R'
    rw [comap_generatedSigmaAlgebra_pulledBack, comap_generatedSigmaAlgebra_pulledBack,
      MeasurableSpace.comap_comp, ← Function.iterate_succ, Function.iterate_succ',
      ← MeasurableSpace.comap_comp, ← MeasurableSpace.comap_sup]
    exact MeasurableSpace.comap_mono h
  have hr := (ksEntropyPartition_le_add_condEntropy hf Q P').trans
    (add_le_add (rate_le hf P' R' h') le_rfl)
  unfold P' R' at hr
  rwa [comap_generatedSigmaAlgebra_pulledBack, MeasurePartition.pulledBack_cells,
    condEntropy_comap_pullback (generatedSigmaAlgebra_le P) hf s R] at hr

variable {T : X ≃ X} {Y : Type} [mY : MeasurableSpace Y] [Fintype Y] [StandardBorelSpace Y]
  {a : X → Y}

omit mX [StandardBorelSpace X] [Fintype Y] [StandardBorelSpace Y] in
/-- At time zero the window consists of symbols at times `0, -1, ..., 1-n`. -/
abbrev window (T : X ≃ X) (a : X → Y) (n : ℕ) : MeasurableSpace X :=
  ⨆ j : Fin n, mY.comap (fun x => past T a x j)

omit mX [StandardBorelSpace X] [Fintype Y] [StandardBorelSpace Y] in
theorem window_mono : Monotone (window T a) := by
  intro m n hmn
  exact iSup_le fun j => le_iSup (fun k : Fin n => mY.comap (fun x => past T a x k))
    ⟨j, j.isLt.trans_le hmn⟩

omit mX [StandardBorelSpace X] [Fintype Y] [StandardBorelSpace Y] in
theorem iSup_window : (⨆ n, window T a n) = pastAlg T a := by
  have he : pastAlg T a = ⨆ j : ℕ, mY.comap (fun x => past T a x j) :=
    comap_process_pi (fun j x => past T a x j)
  rw [he]
  refine le_antisymm (iSup_le fun n => iSup_le fun j => le_iSup
    (fun k : ℕ => mY.comap (fun x => past T a x k)) j) (iSup_le fun j => ?_)
  exact (le_iSup (fun k : Fin (j + 1) => mY.comap (fun x => past T a x k))
    ⟨j, Nat.lt_succ_self j⟩).trans (le_iSup (window T a) (j + 1))

omit mX [StandardBorelSpace X] [Fintype Y] [StandardBorelSpace Y] in
theorem window_shift (n : ℕ) :
    (window T a n).comap T ≤ mY.comap (a ∘ T) ⊔ window T a n := by
  unfold window
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le ?_
  rintro ⟨_ | j, hj⟩
  · rw [MeasurableSpace.comap_comp]
    exact le_sup_left
  · simp only [MeasurableSpace.comap_comp, Function.comp_def, past_succ]
    exact (le_iSup (fun k : Fin n => mY.comap (fun x => past T a x k))
      ⟨j, Nat.lt_of_succ_lt hj⟩).trans le_sup_right

omit [StandardBorelSpace X] [IsProbabilityMeasure μ] in
theorem window_partition (hi : Measurable T.symm) (ha : Measurable a) (n : ℕ) :
    ∃ P : MeasurePartition μ (Fin n → Y), generatedSigmaAlgebra μ P = window T a n := by
  have hb : Measurable (fun x (j : Fin n) => past T a x j) :=
    measurable_pi_iff.mpr fun j => ha.comp (hi.iterate j)
  refine ⟨symbol μ hb, ?_⟩
  rw [symbol_alg]
  exact comap_process_pi (fun (j : Fin n) x => past T a x j)

/-- Passing to longer and longer past windows at a fixed future time. -/
theorem past_bound (hT : MeasurePreserving T μ μ) (hi : Measurable T.symm)
    (ha : Measurable a) (Q : MeasurePartition μ ι) (s : ℕ) :
    ksEntropyPartition T Q ≤ pastEntropy μ hT.measurable ha +
      condEntropy μ (MeasurableSpace.comap T^[s] (pastAlg T a)) Q.cells := by
  let R := symbol μ (ha.comp hT.measurable)
  let _ := R.index_nonempty
  let _ := Q.index_nonempty
  have hle : ∀ n, window T a n ≤ mX := fun n =>
    (le_iSup (window T a) n).trans
      (iSup_window.le.trans (measurable_past hi ha).comap_le)
  have hr := condEntropy_tendsto_iSup (window T a) window_mono hle R
  have hq := condEntropy_tendsto_iSup
    (fun n => MeasurableSpace.comap T^[s] (window T a n))
    (fun _ _ h => MeasurableSpace.comap_mono (window_mono h))
    (fun n => shifted_le (hle n) hT s) Q
  rw [iSup_window] at hr
  rw [← MeasurableSpace.comap_iSup, iSup_window] at hq
  refine ge_of_tendsto' (hr.add hq) fun n => ?_
  obtain ⟨P, hP⟩ := window_partition (μ := μ) hi ha n
  have hw : (generatedSigmaAlgebra μ P).comap T ≤
      generatedSigmaAlgebra μ R ⊔ generatedSigmaAlgebra μ P := by
    unfold R
    rw [hP, symbol_alg]
    exact window_shift n
  simpa only [hP] using shifted_bound hT P R hw Q s

/-- Even without generation, the one-step cost is the entropy rate of
the observed symbol process (with the first symbol read at time one). -/
theorem pastEntropy_eq_partition (hT : MeasurePreserving T μ μ) (hi : Measurable T.symm)
    (ha : Measurable a) :
    pastEntropy μ hT.measurable ha = ksEntropyPartition T (symbol μ (ha.comp hT.measurable)) := by
  let P := symbol μ (ha.comp hT.measurable)
  have hA : pastAlg T a ≤ mX := (measurable_past hi ha).comap_le
  have hp : generatedSigmaAlgebra μ P ≤ (pastAlg T a).comap T := by
    unfold P
    rw [symbol_alg, refinement]
    exact le_sup_left
  refine le_antisymm
    (PartialEntropy.condEntropy_le_ksEntropyPartition hA (increasing T a) hT P hp) ?_
  have he := condEntropy_eq_zero_of_ae_measurable
    ((MeasurableSpace.comap_mono hA).trans hT.measurable.comap_le) P
    (fun i => le_eventuallyMeasurableSpace _ (hp _ (measurableSet_generatedSigmaAlgebra_cell P i)))
  simpa only [Function.iterate_one, he, add_zero] using past_bound hT hi ha P 1

/-- If the full past names generate modulo null sets, the conditional cost
of the next symbol realizes the entire KS entropy. No finiteness assumption
on KS entropy is needed. -/
theorem pastEntropy_eq_ksEntropy (hT : MeasurePreserving T μ μ) (hi : Measurable T.symm)
    (ha : Measurable a) (hgen : mX ≤ eventuallyMeasurableSpace
      (⨆ n : ℕ, MeasurableSpace.comap T^[n] (pastAlg T a)) (ae μ)) :
    (pastEntropy μ hT.measurable ha : EReal) = ksEntropy μ T := by
  have hA : pastAlg T a ≤ mX := (measurable_past hi ha).comap_le
  refine le_antisymm (PartialEntropy.oneStep_le_ksEntropy hA (increasing T a) hT
    (past_step hT.measurable hi ha)) (iSup_le fun n => iSup_le fun Q => ?_)
  apply EReal.coe_le_coe
  have hlim := (tendsto_const_nhds (x := pastEntropy μ hT.measurable ha)).add
    (generated hA (increasing T a) hT hgen Q)
  rw [add_zero] at hlim
  exact ge_of_tendsto' hlim (past_bound hT hi ha Q)

/-- The endpoint of the entropy profile for a generating finite-symbol past. -/
theorem terminal_observation (hT : MeasurePreserving T μ μ) (hi : Measurable T.symm)
    (ha : Measurable a) {b : ℝ} (H : ObservationData μ T (pastLabel T hi ha) b) :
    (b : EReal) = ksEntropy μ T ∧
      ObservationData μ T (pastLabel T hi ha) (ksEntropy μ T).toReal := by
  have he : b = pastEntropy μ hT.measurable ha :=
    IsLUB.unique H.step (past_step hT.measurable hi ha)
  have he' := pastEntropy_eq_ksEntropy hT hi ha H.gen
  rw [← he] at he'
  exact ⟨he', by rwa [← he', EReal.toReal_coe]⟩

/-- Separation of names on a conull measurable subset suffices. -/
theorem terminal_of_injOn (hT : MeasurePreserving T μ μ) (hi : Measurable T.symm)
    (ha : Measurable a) {s : Set X} (hs : MeasurableSet s) (hfull : ∀ᵐ x ∂μ, x ∈ s)
    (hsep : Set.InjOn (fun x (n : ℕ) => past T a (T^[n] x)) s) :
    (pastEntropy μ hT.measurable ha : EReal) = ksEntropy μ T :=
  (terminal_observation hT hi ha (past_observation hT.measurable hi ha hs hfull hsep)).1

/-- A finite-symbol past which is both subordinate and entropy realizing,
under the compact backward contraction hypotheses of `exists_observation`. -/
theorem exists_terminal [MetricSpace X] [CompactSpace X] [BorelSpace X]
    (hT : MeasurePreserving T μ μ) (hi : Measurable T.symm)
    {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) (hlt : ρ < 1) (hc : ContractsPast T ε ρ) :
    ∃ k : ℕ, ∃ a : X → Fin k → Bool, ∃ ha : Measurable a,
      (pastEntropy μ hT.measurable ha : EReal) = ksEntropy μ T ∧
      ObservationData μ T (pastLabel T hi ha) (ksEntropy μ T).toReal ∧
      LocallySubordinate μ T ε ρ (past T a) := by
  obtain ⟨k, a, ha, h, hl⟩ := exists_observation hT hi hε hρ hlt hc
  obtain ⟨he, ho⟩ := terminal_observation hT hi ha h
  exact ⟨k, a, ha, he, ho, hl⟩

end InvariantGraphs.Terminal
