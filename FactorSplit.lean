import GeometricBound
import ProductGeometry
import ErgodicTheory.Entropy.Relative.MovingLimit

/-!
# Identifying the transverse entropy with the slow factor

For a finite stationary process p with slow coordinate b ∘ p, the entropy
given the full past splits as the entropy of the slow process plus the cost
of the next symbol given the full past and the whole slow itinerary. The
measure may have arbitrary dependence between the two coordinates.

We apply the partition-level Abramov–Rokhlin theorem of
`lean4-ergodic-theory` over the strictly future slow symbols. A finite
past calculation and Lévy convergence identify the relative entropy with
the one-step cost of the fast plaque.
-/

open MeasureTheory MeasurableSpace Filter ErgodicTheory.Entropy
open SmoothDynamics.Subordinate InvariantGraphs.PartitionBridge
open SmoothDynamics.TwoSpeed (fastAlg fast_eq)

namespace InvariantGraphs.FactorSplit

variable {X I J : Type} {F : MeasurableSpace X} [mX : MeasurableSpace X]
    [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ X}
    [mI : MeasurableSpace I] [mJ : MeasurableSpace J] {p : X → I} {b : I → J}

omit [StandardBorelSpace X] [IsProbabilityMeasure μ] mI in
private theorem join_succ [Fintype I] (hT : MeasurePreserving T μ μ)
    (P : MeasurePartition μ I) (n : ℕ) :
    generatedSigmaAlgebra μ (ksJoin hT P (n+1)) =
      (generatedSigmaAlgebra μ P).comap T^[n] ⊔ generatedSigmaAlgebra μ (ksJoin hT P n) := by
  apply le_antisymm (generateFrom_le ?_) (sup_le ?_
    (generatedSigmaAlgebra_ksJoin_mono hT P (Nat.le_succ n)))
  · rintro _ ⟨f, rfl⟩
    rw [ksJoin_cells, ksJoinCells_apply]
    refine MeasurableSet.iInter fun k => ?_
    by_cases hk : k.val < n
    · have hr : generatedSigmaAlgebra μ (ksJoin hT P n) ≤
          (generatedSigmaAlgebra μ P).comap T^[n] ⊔ generatedSigmaAlgebra μ (ksJoin hT P n) :=
        le_sup_right
      exact hr _ (measurableSet_preimage_cells hT P n ⟨k.val, hk⟩ (f k))
    · have he : k.val = n := by omega
      rw [he]
      have hl : (generatedSigmaAlgebra μ P).comap T^[n] ≤
          (generatedSigmaAlgebra μ P).comap T^[n] ⊔ generatedSigmaAlgebra μ (ksJoin hT P n) :=
        le_sup_left
      exact hl _ ⟨_, measurableSet_generatedSigmaAlgebra_cell P (f k), rfl⟩
  · simpa only [generatedSigmaAlgebra_ksJoin_one] using
      comap_iterate_generatedSigmaAlgebra_ksJoin_le hT P n 1

omit mX [StandardBorelSpace X] in
private theorem window_step (T : X ≃ X) (p : X → I) (n : ℕ) :
    (Terminal.window T p (n+1)).comap T = mI.comap (p ∘ T) ⊔ Terminal.window T p n := by
  unfold Terminal.window
  rw [MeasurableSpace.comap_iSup]
  refine le_antisymm (iSup_le ?_) (sup_le ?_ (iSup_le ?_))
  · rintro ⟨_ | j, hj⟩
    · rw [comap_comp]
      exact le_sup_left
    · simp only [comap_comp, Function.comp_def, past_succ]
      exact le_sup_of_le_right (le_iSup
        (fun k : Fin n => mI.comap (fun x => past T p x k)) ⟨j, Nat.lt_of_succ_lt_succ hj⟩)
  · refine le_iSup_of_le (0 : Fin (n+1)) ?_
    rw [comap_comp]
    exact le_rfl
  · intro j
    refine le_iSup_of_le j.succ ?_
    simp only [comap_comp, Function.comp_def, Fin.val_succ, past_succ, le_refl]

variable [Fintype I] [StandardBorelSpace I]

omit [StandardBorelSpace X] [IsProbabilityMeasure μ] in
private theorem shifted_window (hT : MeasurePreserving T μ μ) (hp : Measurable p)
    (hf : mI.comap (p ∘ T) ⊔ F.comap T = mI.comap (p ∘ T) ⊔ F) (n : ℕ) :
    (Terminal.window T p n ⊔ F).comap T^[n] =
      generatedSigmaAlgebra μ (ksJoin hT (symbol μ (hp.comp hT.measurable)) n) ⊔ F := by
  induction n with
  | zero =>
    have h0 : generatedSigmaAlgebra μ (ksJoin hT (symbol μ (hp.comp hT.measurable)) 0) = ⊥ := by
      apply eq_bot_iff.mpr (generateFrom_le ?_)
      rintro _ ⟨f, rfl⟩
      rw [ksJoin_cells, ksJoinCells_apply, Set.iInter_of_empty]
      exact MeasurableSet.univ
    simp [h0, Terminal.window]
  | succ n ih =>
    rw [Function.iterate_succ', ← comap_comp, MeasurableSpace.comap_sup, window_step,
      sup_right_comm, hf, sup_right_comm, sup_assoc, MeasurableSpace.comap_sup,
      ih, join_succ, symbol_alg, sup_assoc]

/-- Relative entropy as a one-step conditional entropy. The assumption on F
expresses that retaining the incoming symbol compensates for shifting F. -/
theorem relative_eq_step (hT : MeasurePreserving T μ μ) (hi : Measurable T.symm)
    (hp : Measurable p) (hF : F ≤ mX) (hinv : F.comap T ≤ F)
    (hf : mI.comap (p ∘ T) ⊔ F.comap T = mI.comap (p ∘ T) ⊔ F) :
    condKsEntropyPartition F T (symbol μ (hp.comp hT.measurable)) =
      condEntropy μ (pastAlg T p ⊔ F) (symbol μ (hp.comp hT.measurable)).cells := by
  let P := symbol μ (hp.comp hT.measurable)
  let _ := P.index_nonempty
  let C (n : ℕ) := Terminal.window T p n ⊔ F
  have hm : Monotone C := fun _ _ h => sup_le_sup (Terminal.window_mono h) le_rfl
  have hs : (⨆ n, C n) = pastAlg T p ⊔ F := by
    unfold C
    rw [iSup_sup_eq, Terminal.iSup_window, iSup_const]
  have hl : ∀ n, C n ≤ mX := fun n =>
    (le_iSup C n).trans (hs.le.trans (sup_le (measurable_past hi hp).comap_le hF))
  have he (n : ℕ) : condKsEntropySeq F T P n =
      ∑ j ∈ Finset.range n, condEntropy μ (C j) P.cells := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ConcreteEntropy.append hF hT P n, ih, Finset.sum_range_succ,
        ← shifted_window hT hp hf n, MeasurePartition.pulledBack_cells,
        condEntropy_comap_pullback (hl n) hT n]
      exact congrArg (_ + ·) (condKsEntropySeq_one (C n) T P)
  have ht := condEntropy_tendsto_iSup C hm hl P
  rw [hs] at ht
  refine tendsto_nhds_unique (tendsto_condKsEntropySeq hF hT hinv P) (ht.cesaro.congr ?_)
  intro n
  rw [he, div_eq_inv_mul]

variable [Fintype J] [StandardBorelSpace J]

/-- The partial entropy gained on adding the slow direction equals the
entropy rate of the slow factor process. No independence, ergodicity or
generating hypothesis on p is needed. -/
theorem past_eq_add (hT : MeasurePreserving T μ μ) (hi : Measurable T.symm)
    (hp : Measurable p) (hb : Measurable b) :
    pastEntropy μ hT.measurable hp = pastEntropy μ hT.measurable (hb.comp hp) +
      condEntropy μ (fastAlg T p b) (symbol μ (hp.comp hT.measurable)).cells := by
  let P := symbol μ (hp.comp hT.measurable)
  let Q := symbol μ ((hb.comp hp).comp hT.measurable)
  let _ := P.index_nonempty
  let F := ⨆ k : ℕ, (generatedSigmaAlgebra μ Q).comap T^[k]
  let _ : MeasurableSpace X := mX
  have hF : F ≤ mX := iSup_le (ConcreteEntropy.shifted_le (generatedSigmaAlgebra_le Q) hT)
  have hs : generatedSigmaAlgebra μ Q ⊔ F.comap T = F := by
    unfold F
    rw [MeasurableSpace.comap_iSup]
    simpa only [Function.iterate_zero, MeasurableSpace.comap_id, Function.iterate_succ, comap_comp] using
      sup_iSup_nat_succ (fun k : ℕ => (generatedSigmaAlgebra μ Q).comap T^[k])
  have hinv : F.comap T ≤ F := le_sup_right.trans hs.le
  have hq : generatedSigmaAlgebra μ Q ≤ mI.comap (p ∘ T) := by
    unfold Q
    rw [symbol_alg]
    exact (hb.comp (measurable_iff_comap_le.mpr (le_refl (mI.comap (p ∘ T))) :
      Measurable[mI.comap (p ∘ T)] (p ∘ T))).comap_le
  have hf : mI.comap (p ∘ T) ⊔ F.comap T = mI.comap (p ∘ T) ⊔ F := by
    conv_rhs => rw [← hs, ← sup_assoc, sup_eq_left.mpr hq]
  have ha : pastAlg T p ⊔ F = fastAlg T p b := by
    rw [fast_eq]
    have h0 : mJ.comap (fun x => b (p (T^[0] x))) ≤ pastAlg T p :=
      (hb.comp ((measurable_pi_apply 0).comp (measurable_iff_comap_le.mpr
        (le_refl (pastAlg T p)) : Measurable[pastAlg T p] (past T p)))).comap_le
    conv_rhs => rw [← sup_iSup_nat_succ, ← sup_assoc, sup_eq_left.mpr h0]
    unfold F Q
    simp only [symbol_alg, comap_comp, Function.comp_def, Function.iterate_succ_apply']
  have href (n : ℕ) (f : Fin n → I) :
      (ksJoin hT P n).cells f ≤ᵐ[μ] (ksJoin hT Q n).cells (b ∘ f) := by
    rw [ksJoin_cells, ksJoin_cells, ksJoinCells_apply, ksJoinCells_apply]
    refine Eventually.of_forall fun x hx => Set.mem_iInter.mpr fun k => ?_
    exact congrArg b (show p (T (T^[k.val] x)) = f k from Set.mem_iInter.mp hx k)
  rw [Terminal.pastEntropy_eq_partition hT hi hp,
    Terminal.pastEntropy_eq_partition hT hi (hb.comp hp),
    abramovRokhlin_partition hF hT hinv Q P (fun _ f => b ∘ f) href
      (iSup_generatedSigmaAlgebra_ksJoin_eq hT Q), relative_eq_step hT hi hp hF hinv hf, ha]

section Quotient

variable {Y : Type} [mY : MeasurableSpace Y] [StandardBorelSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] {π : X → Y} {S : Y ≃ Y} {q : Y → J}

/-- If a finite process is pulled back from a generating observation of
a factor, its entropy in the original system is the factor KS entropy. -/
theorem past_factor_ks (hT : MeasurePreserving T μ μ) (hi : Measurable T.symm)
    (hS : MeasurePreserving S ν ν) (hj : Measurable S.symm)
    (hπ : MeasurePreserving π μ ν) (h : Function.Semiconj π T S)
    {u : X → J} (hu : Measurable u) (hq : Measurable q) (he : u = q ∘ π)
    (hgen : Function.Injective (fun y (n : ℕ) => past S q (S^[n] y))) :
    (pastEntropy μ hT.measurable hu : EReal) = ksEntropy ν S := by
  have hinv : Function.Semiconj π T.symm S.symm := by
    intro x
    apply S.injective
    rw [S.apply_symm_apply, ← h, T.apply_symm_apply]
  have hpast : pastAlg T u = (pastAlg S q).comap π := by
    unfold pastAlg
    rw [comap_comp]
    congr 1
    funext x n
    exact (congrFun he _).trans (congrArg q (hinv.iterate_right n x))
  have hh := Transport.oneStep hπ h hS.measurable (measurable_past hj hq).comap_le
    (past_step hS.measurable hj hq)
  rw [← hpast] at hh
  rw [IsLUB.unique (past_step hT.measurable hi hu) hh]
  exact Terminal.terminal_of_injOn hS hj hq MeasurableSet.univ
    (ae_of_all ν fun _ => Set.mem_univ _) hgen.injOn

end Quotient

section Product

variable {Y : Type} [mY : MeasurableSpace Y] [StandardBorelSpace Y]
    {ν : Measure (X × Y)} [IsProbabilityMeasure ν] {f : X ≃ X} {g : Y ≃ Y}
    {a : X → I} {d : Y → J}

omit [Fintype I] [StandardBorelSpace I] in
/-- The slow entropy of a pair of finite observations is the KS entropy
of the slow marginal, provided the slow observation generates. -/
theorem past_snd_ks (hT : MeasurePreserving (f.prodCongr g) ν ν)
    (hp : Measurable (Prod.map a d)) (hd : Measurable d)
    (hgen : Function.Injective (fun y (n : ℕ) => past g d (g^[n] y))) :
    (pastEntropy ν hT.measurable (measurable_snd.comp hp) : EReal) =
      ksEntropy (ν.map Prod.snd) g := by
  obtain ⟨z, _⟩ := (ae_of_all ν fun _ => True.intro).exists
  have hg : Measurable g :=
    (hT.measurable.comp (measurable_prodMk_left (x := z.1))).snd
  have he : Function.Semiconj Prod.snd (f.prodCongr g) g := fun _ => rfl
  have hS := ProductGeometry.marginal hT measurable_snd hg he
  exact past_factor_ks hT (GeometricBound.inverse_measurable hT.measurable) hS
    (GeometricBound.inverse_measurable hg) ⟨measurable_snd, rfl⟩ he
    (measurable_snd.comp hp) hd rfl hgen

end Product

end InvariantGraphs.FactorSplit
