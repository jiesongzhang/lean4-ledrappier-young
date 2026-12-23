import LedrappierYoung.CodeBound
import SmoothDynamicsErgodic.FiltrationInfo
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-!
# Finite tests of a transverse coordinate

On a set of arbitrarily large measure each finite test of the fine label
is uniformly separated inside the coarse fibres. Refining a Polish topology
on the source gives the compactness argument for merely Borel coordinates.
-/

open MeasureTheory MeasurableSpace Set Filter InvariantGraphs ErgodicTheory.Entropy
open SmoothDynamicsErgodic
open scoped ENNReal

namespace LedrappierYoung

variable {X : Type} [mX : MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {I : Type} [Fintype I]

/-- A finite readout of the fine label suffices to approximate its conditional entropy. -/
theorem finite_test (F : Label X) (P : MeasurePartition μ I) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : Block X, (∀ x y, F.l x = F.l y → R.read x = R.read y) ∧
      condEntropy μ (generatedSigmaAlgebra μ (symbolPartition μ R.meas)) P.cells ≤
        condEntropy μ F.alg P.cells + ε := by
  let G := fun n => MeasurableSpace.comap F.l (generateFrom (countablePartition F.Y n))
  have hm : Monotone G := monotone_nat_of_le_succ fun n =>
    MeasurableSpace.comap_mono (generateFrom_countablePartition_le_succ F.Y n)
  have hl : ∀ n, G n ≤ mX := fun n =>
    (MeasurableSpace.comap_mono (generateFrom_countablePartition_le F.Y n)).trans F.le
  have he : (⨆ n, G n) = F.alg := by
    dsimp only [G, Label.alg]
    rw [← MeasurableSpace.comap_iSup, iSup_generateFrom, generateFrom_iUnion_countablePartition]
  let _ := P.index_nonempty
  have ht := condEntropy_tendsto_iSup G hm hl P
  rw [he] at ht
  obtain ⟨n, hn⟩ := (ht.eventually_lt_const (lt_add_of_pos_right _ hε)).exists
  let J := ↥(countablePartition F.Y n)
  let _ : MeasurableSpace J := ⊤
  let _ : MeasurableSingletonClass J := ⟨fun _ => trivial⟩
  let r : X → J := fun x => ⟨_, countablePartitionSet_mem n (F.l x)⟩
  have hc (i : J) : r ⁻¹' {i} = F.l ⁻¹' i.val := by
    ext x
    change r x = i ↔ _
    rw [← Subtype.val_inj]
    exact countablePartitionSet_eq_iff _ i.property
  have hr : Measurable r := measurable_to_countable' fun i =>
    (hc i).symm ▸ F.meas (measurableSet_countablePartition _ i.property)
  refine ⟨⟨J, inferInstance, inferInstance, inferInstance, r, hr⟩, ?_, ?_⟩
  · intro x y h
    change r x = r y
    exact Subtype.ext (congrArg (countablePartitionSet n) h)
  · have h : (symbolPartition μ hr).cells = (finiteLabel μ F.meas n).cells := funext hc
    change condEntropy μ (generatedSigmaAlgebra μ (symbolPartition μ hr)) P.cells ≤ _
    rw [show generatedSigmaAlgebra μ (symbolPartition μ hr) =
        generatedSigmaAlgebra μ (finiteLabel μ F.meas n) by unfold generatedSigmaAlgebra; rw [h],
      generated_finiteLabel]
    exact hn.le

variable {Z : Type} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [SecondCountableTopology Z] {π : X → Z}

/-- No topology on the space of plaques is needed. A finite test determined
by the coarse label and the coordinate is locally constant along each fibre
on a common large set, with one radius for all fibres. -/
theorem separate_test (L : Label X) (R : Block X) (hp : Measurable π)
    {S : Set X} (hs : ∀ᵐ x ∂μ, x ∈ S)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, L.l x = L.l y → π x = π y → R.read x = R.read y)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : Set X, MeasurableSet K ∧ μ.real Kᶜ < δ ∧ ∃ d > 0, ∀ x ∈ K, ∀ y ∈ K,
      L.l x = L.l y → dist (π x) (π y) < d → R.read x = R.read y := by
  obtain ⟨N, hn, hm, hz⟩ := exists_measurable_superset_of_null (ae_iff.mp hs)
  let := upgradeStandardBorel X
  let := upgradeStandardBorel L.Y
  let := upgradeStandardBorel R.I
  obtain ⟨t, hle, hc, hpol⟩ := (L.meas.prodMk (hp.prodMk R.meas)).exists_continuous
  have ht : @BorelSpace X t mX := by
    constructor
    rw [eq_borel_upgradeStandardBorel X, borel_eq_borel_of_le hpol _ hle]
    infer_instance
  let _ : TopologicalSpace X := t
  have hc₁ : Continuous L.l := hc.fst
  have hc₂ : Continuous π := hc.snd.fst
  have hc₃ : Continuous R.read := hc.snd.snd
  obtain ⟨K, hk, hK, hsmall⟩ := hm.compl.exists_isCompact_sdiff_lt
    (measure_ne_top μ _) (ENNReal.ofReal_pos.mpr hδ).ne'
  have hks : K ⊆ S := fun x hx => Classical.byContradiction fun h => hk hx (hn h)
  have he : μ Kᶜ ≤ μ (Nᶜ \ K) := by
    calc
      _ ≤ μ ((Nᶜ \ K) ∪ N) := measure_mono (by
        intro x hx
        by_cases h : x ∈ N
        · exact Or.inr h
        · exact Or.inl ⟨h, hx⟩)
      _ ≤ _ := (measure_union_le _ _).trans (by rw [hz, add_zero])
  refine ⟨K, hK.measurableSet, ENNReal.toReal_lt_of_lt_ofReal (he.trans_lt hsmall), ?_⟩
  let B := (K ×ˢ K) ∩ {p : X × X | L.l p.1 = L.l p.2} ∩
    {p : X × X | R.read p.1 ≠ R.read p.2}
  have hb : IsCompact B := by
    refine ((hK.prod hK).inter_right
      (isClosed_eq (hc₁.comp continuous_fst) (hc₁.comp continuous_snd))).inter_right ?_
    have : DiscreteTopology R.I := by infer_instance
    exact (isClosed_discrete {p : R.I × R.I | p.1 ≠ p.2}).preimage
      ((hc₃.comp continuous_fst).prodMk (hc₃.comp continuous_snd))
  by_cases h : B.Nonempty
  · obtain ⟨p, hpB, hmin⟩ := hb.exists_isMinOn h
      ((hc₂.comp continuous_fst).dist (hc₂.comp continuous_snd)).continuousOn
    refine ⟨dist (π p.1) (π p.2), dist_pos.mpr (fun he =>
      hpB.2 (hsep _ (hks hpB.1.1.1) _ (hks hpB.1.1.2) hpB.1.2 he)), fun x hx y hy he hd => ?_⟩
    by_contra hn
    exact hd.not_ge (hmin (show (x, y) ∈ B from ⟨⟨⟨hx, hy⟩, he⟩, hn⟩))
  · exact ⟨1, one_pos, fun x hx y hy he _ => by
      by_contra hn
      exact h ⟨(x, y), ⟨⟨hx, hy⟩, he⟩, hn⟩⟩

end LedrappierYoung
