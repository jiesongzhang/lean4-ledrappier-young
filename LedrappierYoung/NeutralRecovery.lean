import LedrappierYoung.Reset
import LedrappierYoung.WindowChart
import EntropyOrder
import Terminal

/-!
# A terminal entropy criterion using a transverse code

The coarse past need not generate. Enlarge the observation by the cell
membership vector of an arbitrary test partition. The same transverse
code still resolves the enlarged fine label. The entropy of the test is
bounded by the original partial entropy plus the transverse rate.
-/

open MeasureTheory MeasurableSpace Filter Set ErgodicTheory.Entropy
open InvariantGraphs InvariantGraphs.PartitionBridge InvariantGraphs.ConcreteEntropy
open SmoothDynamics.Subordinate

namespace LedrappierYoung

variable {X : Type} [mX : MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ X} {L F : Label X}
    {Z : Type} [MetricSpace Z] {π : X → Z} {c h : ℝ}

omit [StandardBorelSpace X] [IsProbabilityMeasure μ] in
theorem Resolves.of_conull_refinement (H : Resolves μ T L π c) {L' : Label X}
    {V : Set X} (hm : MeasurableSet V) (hv : ∀ᵐ x ∂μ, x ∈ V)
    (href : ∀ x ∈ V, ∀ y ∈ V, L'.l x = L'.l y → L.l x = L.l y) :
    Resolves μ T L' π c := by
  intro d hd b hb
  obtain ⟨Q, hQ, h⟩ := H d hd b hb
  refine ⟨Q, hQ, ?_⟩
  filter_upwards [h] with n hn
  intro j hj
  obtain ⟨U, hU, hu, hr⟩ := hn j hj
  have he : (U ∩ V)ᶜ =ᵐ[μ] Uᶜ := hv.mono fun x hx => by simp [hx]
  exact ⟨U ∩ V, hU.inter hm, (measureReal_congr he).trans_lt hu,
    fun x y hx hy hl => hr x y hx.1 hy.1 (href _ hx.2 _ hy.2 hl)⟩

private theorem next_cost_le {ι : Type} [Fintype ι] (ht : MeasurePreserving T μ μ)
    (hf : ObservationData μ T F h) (hinc : L.alg ≤ L.alg.comap T)
    (hle : F.alg ≤ L.alg) (P : MeasurePartition μ ι)
    (hp : generatedSigmaAlgebra μ P ≤ L.alg.comap T) :
    condEntropy μ L.alg P.cells ≤ h := by
  let _ := P.index_nonempty
  have hl := shifted_le F.le ht
  have hz := condEntropy_eq_zero_of_ae_measurable (iSup_le hl) P
    (fun i => hf.gen _ (P.measurable i))
  have hlim := (tendsto_const_nhds (x := h)).add
    (condEntropy_tendsto_iSup _ (shifted_mono hf.inc) hl P)
  rw [hz, add_zero] at hlim
  exact ge_of_tendsto' hlim (PartialEntropy.cost_le_add_residual L.le hle hinc hf.inc
    (CountablyGenerated.comap F.l) ht hf.step.bound P hp)

variable [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]

private theorem joint_cost {A : Label X} (ht : MeasurePreserving T μ μ)
    (hf : ObservationData μ T F h) (hr : Resolves μ T A π c) (hm : Measurable π)
    {V : Set X} (hv : ∀ᵐ x ∂μ, x ∈ V)
    (hs : ∀ x ∈ V, ∀ y ∈ V, A.l x = A.l y → π x = π y → F.l x = F.l y)
    {ι : Type} [Fintype ι] (P : MeasurePartition μ ι)
    (hstep : A.alg ⊔ generatedSigmaAlgebra μ P ≤ A.alg.comap T) :
    condEntropy μ A.alg P.cells ≤ h + c := by
  let J : Label X := ⟨F.Y × A.Y, inferInstance, inferInstance,
    fun x => (F.l x, A.l x), F.meas.prodMk A.meas⟩
  have he : J.alg = F.alg ⊔ A.alg := comap_prodMk F.l A.l
  have hi : J.alg ≤ J.alg.comap T := by
    rw [he, MeasurableSpace.comap_sup]
    exact sup_le_sup hf.inc (le_sup_left.trans hstep)
  have hj : A.alg ≤ J.alg := le_sup_right.trans he.ge
  have hc := next_cost_le ht hf hi (le_sup_left.trans he.ge) P
    ((le_sup_right.trans hstep).trans (comap_mono hj))
  have hg := hr.entropy_gap (F := J) ht P hstep hm hv
    (fun x hx y hy ha hπ => Prod.ext (hs x hx y hy ha hπ) ha)
  linarith only [hc, hg]


/-- Bound KS entropy by the partial entropy plus the cost of resolving
the fine label inside a coarse past. A finite observation need only
recover that past on a set of full measure. -/
theorem Resolves.ksEntropy_le (H : Resolves μ T L π c)
    (ht : MeasurePreserving T μ μ) (hi : Measurable T.symm)
    (hf : ObservationData μ T F h) (hm : Measurable π)
    {U : Set X} (hu : ∀ᵐ x ∂μ, x ∈ U)
    (hs : ∀ x ∈ U, ∀ y ∈ U, L.l x = L.l y → π x = π y → F.l x = F.l y)
    (B : Block X) {V : Set X} (hv : MeasurableSet V) (hv' : ∀ᵐ x ∂μ, x ∈ V)
    (hb : ∀ x ∈ V, ∀ y ∈ V, past T B.read x = past T B.read y → L.l x = L.l y) :
    ksEntropy μ T ≤ ((h + c : ℝ) : EReal) := by
  classical
  refine iSup_le fun n => iSup_le fun Q => EReal.coe_le_coe_iff.mpr ?_
  let b (x : X) (i : Fin n) : Bool := if x ∈ Q.cells i then true else false
  have hbm : Measurable b := measurable_pi_iff.mpr fun i =>
    Measurable.ite (Q.measurable i) measurable_const measurable_const
  let a := fun x => (B.read x, b x)
  have ha : Measurable a := B.meas.prodMk hbm
  let A := pastLabel T hi ha
  have href (x) (hx : x ∈ V) (y) (hy : y ∈ V) (he : A.l x = A.l y) : L.l x = L.l y := by
    apply hb x hx y hy
    funext j
    exact congrArg Prod.fst (congrFun (show past T a x = past T a y from he) j)
  have hr := H.of_conull_refinement hv hv' href
  have hsep (x) (hx : x ∈ U ∩ V) (y) (hy : y ∈ U ∩ V) (he : A.l x = A.l y) :=
    hs x hx.1 y hy.1 (href x hx.2 y hy.2 he)
  let P := symbol μ (ha.comp ht.measurable)
  have hstep : A.alg ⊔ generatedSigmaAlgebra μ P ≤ A.alg.comap T := by
    change pastAlg T a ⊔ generatedSigmaAlgebra μ (symbol μ (ha.comp ht.measurable)) ≤
      (pastAlg T a).comap T
    rw [symbol_alg, refinement, sup_comm]
  have hc : pastEntropy μ ht.measurable ha ≤ h + c :=
    joint_cost ht hf hr hm (hu.and hv') hsep P hstep
  have hq (i : Fin n) : MeasurableSet[pastAlg T a] (Q.cells i) := by
    have hp : Measurable[pastAlg T a] (past T a) := Measurable.of_comap_le le_rfl
    have hm' : Measurable[pastAlg T a] (fun x => b x i) :=
      (measurable_pi_apply i).comp (measurable_snd.comp ((measurable_pi_apply 0).comp hp))
    simpa [b, Set.preimage] using hm' (measurableSet_singleton true)
  have hz := condEntropy_eq_zero_of_ae_measurable (measurable_past hi ha).comap_le Q
    (fun i => le_eventuallyMeasurableSpace _ (hq i))
  have hbound := Terminal.past_bound ht hi ha Q 0
  rw [Function.iterate_zero, MeasurableSpace.comap_id, hz, add_zero] at hbound
  exact hbound.trans hc

end LedrappierYoung
