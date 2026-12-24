import LedrappierYoung.ChartCompare

/-!
# Coding a fast equivalence relation on compact pieces

Fix the past and intersect a fast leaf with compact sets on which the past
is continuous. A measurable bound at the centre makes these intersections
closed sections of a relation with an extra real parameter. The bound can
vary on the same leaf. Equality of sections is independent of this choice.
-/

open Set MeasureTheory Filter SmoothDynamics.FastLeaves

namespace LedrappierYoung

variable {X Z : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z]
    {T : X ≃ X} {f : X → Z} {B : X → ℝ} {r τ : ℝ} {U : Set X}

/-- The exponential estimate has a fixed rate but a centre-dependent constant. -/
def LeafEstimate (T : X ≃ X) (f : X → Z) (U : Set X) (τ r : ℝ)
    (B : X → ℝ) (x : X) : Prop :=
  ∀ y ∈ U, f x = f y → y ∈ leaf T τ x → ∀ n : ℕ,
    dist (T.symm^[n] x) (T.symm^[n] y) ≤ B x * scale (-r) n

private theorem section_bits (hi : Continuous T.symm) (hf : Measurable f)
    (hB : Measurable B) (r : ℝ) {K : Set X} (hK : IsClosed K) (hk : ContinuousOn f K) :
    ∃ c : X → ℕ → Bool, Measurable c ∧ ∀ x y, c x = c y ↔
      {z : K | f x = f z ∧ ∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] (z : X)) ≤ B x * scale (-r) n} =
      {z : K | f y = f z ∧ ∀ n : ℕ, dist (T.symm^[n] y) (T.symm^[n] (z : X)) ≤ B y * scale (-r) n} := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  let R : Set ((X × Z × ℝ) × K) := {p | p.1.2.1 = f p.2 ∧ ∀ n : ℕ,
    dist (T.symm^[n] p.1.1) (T.symm^[n] (p.2 : X)) ≤ p.1.2.2 * scale (-r) n}
  have hR : IsClosed R := by
    unfold R
    rw [ofPred_and]
    apply IsClosed.inter
    · exact isClosed_eq continuous_fst.snd.fst (hk.domRestrict.comp continuous_snd)
    simp only [ofPred_forall]
    exact isClosed_iInter fun n => isClosed_le
      (((hi.iterate n).comp continuous_fst.fst).dist
        ((hi.iterate n).comp (continuous_subtype_val.comp continuous_snd)))
      (continuous_fst.snd.snd.mul continuous_const)
  obtain ⟨c, hc, he⟩ := exists_section_code hR
  exact ⟨fun x => c (x, f x, B x), hc.comp (measurable_id.prodMk (hf.prodMk hB)),
    fun x y => he (x, f x, B x) (y, f y, B y)⟩

/-- For covered centres satisfying the bound, the label distinguishes
precisely the intersections of fast leaves with fibres of f. -/
theorem leaf_sections (hi : Continuous T.symm) (hf : Measurable f)
    (hB : Measurable B) (hr : τ < r)
    {K : ℕ → Set X} (hK : ∀ n, IsClosed (K n) ∧ K n ⊆ U ∧ ContinuousOn f (K n)) :
    ∃ c : X → ℕ → ℕ → Bool, Measurable c ∧ ∀ x y,
      LeafEstimate T f U τ r B x → LeafEstimate T f U τ r B y →
      (∃ j, y ∈ K j) → (c x = c y ↔ f x = f y ∧ y ∈ leaf T τ x) := by
  choose c hc he using fun i => section_bits hi hf hB r (hK i).1 (hK i).2.2
  let W (x : X) (i : ℕ) := {z : K i | f x = f z ∧ ∀ n : ℕ,
    dist (T.symm^[n] x) (T.symm^[n] (z : X)) ≤ B x * scale (-r) n}
  have spec (x : X) (hx : LeafEstimate T f U τ r B x) (i : ℕ) (z : K i) :
      z ∈ W x i ↔ f x = f z ∧ (z : X) ∈ leaf T τ x := by
    refine ⟨fun hz => ⟨hz.1, mem_iff_exp_bound.mpr ?_⟩,
      fun hz => ⟨hz.1, hx z ((hK i).2.1 z.property) hz.1 hz.2⟩⟩
    have hb := dist_nonneg.trans (hz.2 0)
    refine ⟨r, hr, B x, by simpa [scale] using hb, Eventually.of_forall fun n => ?_⟩
    rw [mul_comm (-r)]
    exact hz.2 n
  refine ⟨fun x i => c i x, measurable_pi_iff.mpr hc, fun x y hx hy hy' => ?_⟩
  constructor
  · intro h
    obtain ⟨i, hyi⟩ := hy'
    apply (spec x hx i ⟨y, hyi⟩).mp
    rw [show W x i = W y i from (he i x y).mp (congrFun h i)]
    exact (spec y hy i ⟨y, hyi⟩).mpr ⟨rfl, mem_self _ _ _⟩
  · rintro ⟨hxy, hleaf⟩
    funext i
    apply (he i x y).mpr
    change W x i = W y i
    ext z
    rw [spec x hx, spec y hy, hxy, leaf_eq hleaf]

end LedrappierYoung
