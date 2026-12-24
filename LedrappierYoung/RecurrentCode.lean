import LedrappierYoung.LeafSections
import LedrappierYoung.PastCover
import LedrappierYoung.ReturnEnvelope
import LedrappierYoung.ReturnShrink
import LedrappierYoung.Branching

/-!
# Measurable past and fast-leaf partitions from recurrent estimates

At a good centre the required bound concerns only points of its own
fast leaf with the same past. Good centres need only have positive measure.
A backward visit gives a measurable prefactor at typical centres. Coding
on countably many compact sets then recovers the equivalence classes.
-/

open Set MeasureTheory Filter InvariantGraphs SmoothDynamics.Subordinate
open SmoothDynamics.FastLeaves

namespace LedrappierYoung.Recurrent

variable {X I : Type} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ X} {a : X → I} {τ χ : ℝ} {U E : Set X} {L : Label X}

/-- A block of positive measure for each requested accuracy. The centre
and comparison point need only be regular. The block and its constant
may depend on the rate, which can approach χ from below. -/
def Blocks (μ : Measure X) (T : X ≃ X) (a : X → I) (U : Set X) (τ χ : ℝ) : Prop :=
  ∀ r : ℝ, max 0 τ < r → r < χ → ∃ (K : Set X) (C : ℝ),
    MeasurableSet K ∧ 0 < μ K ∧ 0 < C ∧
      ∀ x ∈ K, x ∈ U → ∀ y ∈ U, past T a x = past T a y → y ∈ leaf T τ x →
        ∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] y) ≤ C * scale (-r) n

/-- The exceptional set consists of singletons. Invariance of E then
makes the refinement identity hold everywhere. -/
def Codes (T : X ≃ X) (a : X → I) (τ : ℝ) (E : Set X) (L : Label X) : Prop :=
  ∀ x y, L.l x = L.l y ↔ x = y ∨
    x ∈ E ∧ y ∈ E ∧ past T a x = past T a y ∧ y ∈ leaf T τ x

omit [MetricSpace X] [MeasurableSpace X] in
private theorem past_back (x y : X) (h : past T a x = past T a y) :
    past T a (T.symm x) = past T a (T.symm y) := by
  funext n
  exact congrFun h (n+1)

variable [IsProbabilityMeasure μ]

section Construction

variable [CompactSpace X] [BorelSpace X] [MeasurableSpace I] [StandardBorelSpace I]

/-- Produce a measurable code on a conull set. A subsequent common
invariant restriction lets several levels share the same exceptional set. -/
theorem Blocks.code (H : Blocks μ T a U τ χ) (hχ : max 0 τ < χ)
    (hi : Continuous T.symm) (ht : Ergodic T.symm μ) (ha : Measurable a)
    (hu : MeasurableSet U) (hu' : ∀ᵐ x ∂μ, x ∈ U)
    (hinv : ∀ x, T x ∈ U ↔ x ∈ U) :
    ∃ c : X → ℕ → ℕ → Bool, Measurable c ∧ ∃ V : Set X, MeasurableSet V ∧
      (∀ᵐ x ∂μ, x ∈ V) ∧ ∀ x ∈ V, ∀ y ∈ V,
        c x = c y ↔ past T a x = past T a y ∧ y ∈ leaf T τ x := by
  obtain ⟨r, hr, hrχ⟩ := exists_between hχ
  obtain ⟨K, C, hK, hk, hc, h⟩ := H r hr hrχ
  let R (x y : X) := x ∈ U ∧ y ∈ U ∧ past T a x = past T a y ∧ y ∈ leaf T τ x
  have back (x) (hx : x ∈ U) : T.symm x ∈ U :=
    (hinv _).mp (by rwa [T.apply_symm_apply])
  have hback (x y : X) (hxy : R x y) : R (T.symm x) (T.symm y) :=
    ⟨back _ hxy.1, back _ hxy.2.1, past_back _ _ hxy.2.2.1, mem_symm_apply_iff.mpr hxy.2.2.2⟩
  obtain ⟨B, hB, hb⟩ := return_envelope ht hback hK hk (max_lt_iff.mp hr).1 hc
    (fun x hx y hxy => h x hx hxy.1 y hxy.2.1 hxy.2.2.1 hxy.2.2.2)
  have hgood : ∀ᵐ x ∂μ, LeafEstimate T (past T a) U τ r B x := by
    filter_upwards [hb, hu'] with x hx hxu y hy he hy'
    exact hx y ⟨hxu, hy, he, hy'⟩
  obtain ⟨N, hN, hm, hn⟩ := exists_measurable_superset_of_null (ae_iff.mp hgood)
  let := upgradeStandardBorel (ℕ → I)
  let := TopologicalSpace.metrizableSpaceMetric (ℕ → I)
  have hf := measurable_past hi.measurable ha
  obtain ⟨D, hD, hd⟩ := compact_cover hf hu hu'
  obtain ⟨c, hcm, he⟩ := leaf_sections hi hf hB (max_lt_iff.mp hr).2 hD
  refine ⟨c, hcm, Nᶜ ∩ ⋃ i, D i, hm.compl.inter
    (MeasurableSet.iUnion fun i => (hD i).1.measurableSet), ?_, ?_⟩
  · filter_upwards [hd, measure_eq_zero_iff_ae_notMem.mp hn] with x hx hx'
    exact ⟨hx', mem_iUnion.mpr hx⟩
  · intro x hx y hy
    exact he _ _ (of_not_not fun h => hx.1 (hN h)) (of_not_not fun h => hy.1 (hN h))
      (mem_iUnion.mp hy.2)

omit [MeasurableSpace I] [StandardBorelSpace I] in
theorem restrict_code [Nonempty X] {c : X → ℕ → ℕ → Bool} (hc : Measurable c) (he : MeasurableSet E)
    (hs : ∀ x ∈ E, ∀ y ∈ E, c x = c y ↔ past T a x = past T a y ∧ y ∈ leaf T τ x) :
    ∃ L : Label X, Codes T a τ E L := by
  classical
  let z : X := Classical.arbitrary X
  let b (x : X) := decide (x ∈ E)
  have hb : Measurable b := measurable_to_bool (by simpa [b, Set.preimage] using he)
  let v (x : X) := (b x, if x ∈ E then z else x, c x)
  have hv : Measurable v :=
    hb.prodMk ((Measurable.ite he measurable_const measurable_id).prodMk hc)
  refine ⟨⟨_, _, inferInstance, v, hv⟩, fun x y => ?_⟩
  change v x = v y ↔ _
  constructor
  · intro h
    by_cases hx : x ∈ E <;> by_cases hy : y ∈ E <;> simp [v, b, hx, hy] at h
    · exact Or.inr ⟨hx, hy, (hs _ hx _ hy).mp h⟩
    · exact Or.inl h.1
  · rintro (rfl | ⟨hx, hy, h⟩)
    · rfl
    · simp [v, b, hx, hy, (hs _ hx _ hy).mpr h]

end Construction

end LedrappierYoung.Recurrent
