import LedrappierYoung.LocalSections

/-!
# A measurable representative of the observed past

On each compact subset of the regular set, minimize an injective real
coordinate over the fibre. The least compact index realizing a past
then selects one representative for every point with that past.
-/

open Set MeasureTheory SmoothDynamics.Subordinate

namespace LedrappierYoung.Recurrent

private theorem compact_representative {X Y : Type} [Nonempty X]
    [TopologicalSpace X] [MeasurableSpace X] [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {f : X → Y} {e : X → ℝ}
    (hf : Continuous f) (he : Continuous e) (hi : MeasurableEmbedding e)
    {K : Set X} (hK : IsCompact K) :
    ∃ z : Y → X, Measurable z ∧ ∀ y ∈ f '' K, z y ∈ K ∧ f (z y) = y := by
  classical
  let S := f '' K
  let A (y : S) := e '' (K ∩ f ⁻¹' {y.val})
  have hc (y : S) : IsCompact (A y) :=
    (hK.inter_right (isClosed_singleton.preimage hf)).image he
  let m (y : S) := sInf (A y)
  have hmin (y : S) : ∃ x ∈ K, f x = y.val ∧ e x = m y := by
    obtain ⟨x, hx, hxy⟩ := y.property
    have hn : (A y).Nonempty := ⟨e x, x, ⟨hx, hxy⟩, rfl⟩
    obtain ⟨u, ⟨hu, huy⟩, hu'⟩ := (hc y).sInf_mem hn
    exact ⟨u, hu, huy, hu'⟩
  have hm : Measurable m := by
    apply measurable_of_Iic
    intro t
    have h : m ⁻¹' Iic t = Subtype.val ⁻¹' (f '' (K ∩ e ⁻¹' Iic t)) := by
      ext y
      change m y ≤ t ↔ y.val ∈ f '' (K ∩ e ⁻¹' Iic t)
      constructor
      · intro hy
        obtain ⟨x, hx, hxy, hx'⟩ := hmin y
        exact ⟨x, ⟨hx, show e x ≤ t from hx'.trans_le hy⟩, hxy⟩
      · rintro ⟨x, ⟨hx, ht⟩, hxy⟩
        exact (csInf_le (hc y).bddBelow (show e x ∈ A y from ⟨x, ⟨hx, hxy⟩, rfl⟩)).trans ht
    rw [h]
    exact ((hK.inter_right (isClosed_Iic.preimage he)).image hf).measurableSet.preimage
      measurable_subtype_coe
  refine ⟨fun y => if hy : y ∈ S then hi.invFun (m ⟨y, hy⟩) else hi.invFun 0,
    Measurable.dite (hi.measurable_invFun.comp hm) measurable_const
      (hK.image hf).measurableSet, ?_⟩
  intro y hy
  obtain ⟨u, hu, huy, heq⟩ := hmin ⟨y, hy⟩
  simp only [dite_eq_left (show y ∈ S from hy), ← heq, hi.leftInverse_invFun u]
  exact ⟨hu, huy⟩

/-- A measurable section on almost every fibre of a standard Borel map.
The representatives lie in any prescribed conull measurable subset. -/
theorem ae_section {X Y : Type} [mX : MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → Y} {U : Set X} (hm : Measurable f) (hu : MeasurableSet U)
    (hf : ∀ᵐ x ∂μ, x ∈ U) :
    ∃ z : Y → X, Measurable z ∧ ∀ᵐ x ∂μ, z (f x) ∈ U ∧ f (z (f x)) = f x := by
  classical
  let _ := nonempty_of_isProbabilityMeasure μ
  let _ := upgradeStandardBorel X
  let _ := upgradeStandardBorel Y
  obtain ⟨t, hle, hc, hpol⟩ := (hm.prodMk (measurable_embeddingReal X)).exists_continuous
  have ht : @BorelSpace X t mX := by
    constructor
    rw [eq_borel_upgradeStandardBorel X, borel_eq_borel_of_le hpol _ hle]
    infer_instance
  let _ : TopologicalSpace X := t
  have hcf : Continuous f := hc.fst
  have hce : Continuous (embeddingReal X) := hc.snd
  choose K hsub hK hsmall using fun n : ℕ => hu.exists_isCompact_sdiff_lt
    (measure_ne_top μ _) (ENNReal.ofReal_pos.mpr (show 0 < 1 / ((n : ℝ) + 1) by positivity)).ne'
  choose g hg hg' using fun n => compact_representative hcf hce
    (measurableEmbedding_embeddingReal X) (hK n)
  let S := ⋃ n, f '' K n
  have hS : MeasurableSet S := .iUnion fun n => ((hK n).image hcf).measurableSet
  let p (y : Y) (n : ℕ) := y ∈ S → y ∈ f '' K n
  have hp (y : Y) : ∃ n, p y n := by
    by_cases hy : y ∈ S
    · obtain ⟨n, hn⟩ := mem_iUnion.mp hy
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h => (hy h).elim⟩
  let i (y : Y) := Nat.find (hp y)
  have hi : Measurable i := measurable_find hp fun n => hS.imp ((hK n).image hcf).measurableSet
  have hg₀ : Measurable (Function.uncurry g) := measurable_from_prod_countable_right hg
  refine ⟨fun y => g (i y) y, hg₀.comp (hi.prodMk measurable_id), ?_⟩
  apply ae_of_large_sets
  intro b hb
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hb
  refine ⟨K n, ?_, ae_of_all μ fun x hx => ?_⟩
  · have hle' : μ (K n)ᶜ ≤ μ (U \ K n) := measure_mono_ae (by
      filter_upwards [hf] with x hx h
      exact ⟨hx, h⟩)
    exact (ENNReal.toReal_lt_of_lt_ofReal (hle'.trans_lt (hsmall n))).trans hn
  · have hx' : f x ∈ S := mem_iUnion.mpr ⟨n, x, hx, rfl⟩
    exact ⟨hsub _ (hg' _ _ (Nat.find_spec (hp (f x)) hx')).1,
      (hg' _ _ (Nat.find_spec (hp (f x)) hx')).2⟩

/-- The choice is constant on every common past. It realizes that past
and belongs to the regular set at almost every point. -/
theorem past_representative {X I : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] [MeasurableSpace I] [StandardBorelSpace I] [Countable I]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ X} {w : X → I} {U : Set X}
    (ht : Measurable T.symm) (hw : Measurable w) (hu : MeasurableSet U)
    (hf : ∀ᵐ x ∂μ, x ∈ U) :
    ∃ z : X → X, Measurable z ∧ (∀ x y, past T w x = past T w y → z x = z y) ∧
      ∀ᵐ x ∂μ, z x ∈ U ∧ past T w (z x) = past T w x := by
  have hp := measurable_past ht hw
  obtain ⟨z, hz, h⟩ := ae_section hp hu hf
  exact ⟨z ∘ past T w, hz.comp hp, fun _ _ he => congrArg z he, h⟩

end LedrappierYoung.Recurrent
