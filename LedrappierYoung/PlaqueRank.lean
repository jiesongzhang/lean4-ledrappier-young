import FiniteFlag
import LedrappierYoung.Bounds

/-!
# Rank bounds from local parametrizations

Exact dimension can be bounded using a single patch of positive outer mass.
For a plaque it is enough to parametrize a relative neighbourhood of a typical
centre. Neither the size of the neighbourhood nor the parametrizations need
to vary measurably with the centre.

A chart of a whole plaque bounds its cumulative dimension. A chart of the
transverse projection bounds the corresponding increment when exactness of
that projection has also been proved.
-/

open MeasureTheory Filter Set Module ErgodicTheory.Entropy
open SmoothDynamics.ConditionalPlaques SmoothDynamics.Subordinate
open scoped ENNReal NNReal Topology

namespace InvariantGraphs.LedrappierYoung

section Measure
variable {X E : Type} [MetricSpace X] [MeasurableSpace X] {ν : Measure X} {d : ℝ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {s : Set E}

/-- The patch can be arbitrary, including a non-Borel set. -/
theorem Exact.le_of_patch (h : Exact ν d) {S : Set X} {m : ℕ}
    (hp : 0 < ν S) (hS : dimH S ≤ m) : d ≤ m := by
  apply ENNReal.ofReal_le_natCast.mp
  rw [← h.2.2]
  exact (iInf₂_le S hp.ne').trans hS

theorem Exact.le_finrank_of_lipschitzOn (h : Exact ν d) {φ : E → X} {K : ℝ≥0}
    (hl : LipschitzOnWith K φ s) (hp : 0 < ν (φ '' s)) : d ≤ finrank ℝ E := by
  apply h.le_of_patch hp
  exact hl.dimH_image_le.trans
    ((dimH_mono (subset_univ s)).trans_eq (Real.dimH_univ_eq_finrank E))

/-- Local Lipschitz control is sufficient, with a separate constant around
each parameter value. -/
theorem Exact.le_finrank_of_locally_lipschitzOn (h : Exact ν d) {φ : E → X}
    (hl : ∀ x ∈ s, ∃ K : ℝ≥0, ∃ t ∈ 𝓝[s] x, LipschitzOnWith K φ t)
    (hp : 0 < ν (φ '' s)) : d ≤ finrank ℝ E := by
  apply h.le_of_patch hp
  exact (dimH_image_le_of_locally_lipschitzOn hl).trans
    ((dimH_mono (subset_univ s)).trans_eq (Real.dimH_univ_eq_finrank E))

/-- The domains and image sets need not be measurable. -/
theorem Exact.le_finrank_of_countable_charts (h : Exact ν d)
    {ι : Type} [Countable ι] {φ : ι → E → X} {K : ι → ℝ≥0} {S : ι → Set E}
    (hl : ∀ i, LipschitzOnWith (K i) (φ i) (S i))
    (hp : 0 < ν (⋃ i, φ i '' S i)) : d ≤ finrank ℝ E := by
  obtain ⟨i, hi⟩ := exists_measure_pos_of_not_measure_iUnion_null hp.ne'
  exact h.le_finrank_of_lipschitzOn (hl i) hi

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y]
    {η : Measure Y} {φ : E → Y}

/-- A differentiable parametrization suffices. No convexity of the domain
or injectivity of the chart is required. -/
theorem Exact.le_finrank_of_differentiableOn (h : Exact η d)
    (hd : DifferentiableOn ℝ φ s) (hp : 0 < η (φ '' s)) : d ≤ finrank ℝ E := by
  apply h.le_of_patch hp
  exact hd.dimH_image_le.trans
    ((dimH_mono (subset_univ s)).trans_eq (Real.dimH_univ_eq_finrank E))

theorem Exact.le_finrank_of_contDiffOn (h : Exact η d)
    (hc : ContDiffOn ℝ 1 φ s) (hp : 0 < η (φ '' s)) : d ≤ finrank ℝ E :=
  h.le_finrank_of_differentiableOn (hc.differentiableOn one_ne_zero) hp

end Measure

section Charts
variable {X Y : Type} [MetricSpace X] [MeasurableSpace X] [StandardBorelSpace X]
    [BorelSpace X] [SecondCountableTopology X] [MetricSpace Y] [MeasurableSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {U : Label X} {d : ℝ} {m : ℕ} {π : X → Y}

/-- A neighbourhood within the labelled plaque projects into the union
of countably many Lipschitz patches of at most the given rank. -/
def PlaqueChartsAt (U : Label X) (π : X → Y) (m : ℕ) (x : X) : Prop :=
  ∃ (φ : ℕ → (Fin m → ℝ) → Y) (K : ℕ → ℝ≥0) (S : ℕ → Set (Fin m → ℝ)),
    (∀ i, LipschitzOnWith (K i) (φ i) (S i)) ∧
    π ⁻¹' (⋃ i, φ i '' S i) ∈ 𝓝[{y | U.l y = U.l x}] x

omit [StandardBorelSpace X] [BorelSpace X] [SecondCountableTopology X] [MeasurableSpace Y] in
/-- A single local parametrization gives the countable cover. -/
theorem PlaqueChartsAt.of_single {x : X} {φ : (Fin m → ℝ) → Y} {K : ℝ≥0}
    {S : Set (Fin m → ℝ)} (hl : LipschitzOnWith K φ S)
    (h : π ⁻¹' (φ '' S) ∈ 𝓝[{y | U.l y = U.l x}] x) : PlaqueChartsAt U π m x := by
  refine ⟨fun _ => φ, fun _ => K, fun _ => S, fun _ => hl, ?_⟩
  simpa only [iUnion_const] using h

/-- It suffices for the parametrization to hold on a non-null family of
centres. No choice of a measurable family of charts is needed. -/
theorem projected_rank (hπ : Measurable π)
    (hex : ∀ᵐ x ∂μ, Exact ((U.law μ x).map π) d)
    (hchart : ∃ᶠ x in ae μ, PlaqueChartsAt U π m x) : d ≤ m := by
  obtain ⟨x, hc, he, hf, hs⟩ := (hchart.and_eventually
    (hex.and ((ae_same_label (μ := μ) U.meas).and
      (SmoothDynamics.ConditionalPlaques.ae_mem_support (μ := μ) U.le)))).exists
  obtain ⟨φ, K, S, hl, hp⟩ := hc
  obtain ⟨V, hV, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hp
  have hm : 0 < U.law μ x V := (Measure.mem_support_iff_forall x).mp hs _ hV
  have hle : V ≤ᵐ[U.law μ x] π ⁻¹' (⋃ i, φ i '' S i) := by
    filter_upwards [hf] with y hy using fun hv => hsub ⟨hv, hy⟩
  have hpos := hm.trans_le ((measure_mono_ae hle).trans (Measure.le_map_apply hπ.aemeasurable _))
  simpa only [finrank_fin_fun] using he.le_finrank_of_countable_charts hl hpos

end Charts

section Flags
variable {X : Type} [MetricSpace X] [MeasurableSpace X] [StandardBorelSpace X]
    [BorelSpace X] [SecondCountableTopology X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ X} {L : ℕ → Label X}
    {q i m : ℕ} {χ δ : ℕ → ℝ}

/-- A local chart bounds the cumulative dimension at any positive level. -/
theorem FlagFormula.plaque_rank (H : FlagFormula μ T L q χ δ) (hi : 1 ≤ i) (hiq : i ≤ q)
    (hc : ∃ᶠ x in ae μ, PlaqueChartsAt (L i) id m x) : δ i ≤ m := by
  refine projected_rank measurable_id ?_ hc
  simpa only [Measure.map_id] using H.exact.mono (fun _ hx => hx i hi hiq)

/-- At the first level the cumulative bound is already an increment bound. -/
theorem FlagFormula.first_rank (H : FlagFormula μ T L q χ δ) (hq : 1 ≤ q)
    (hc : ∃ᶠ x in ae μ, PlaqueChartsAt (L 1) id m x) :
    0 ≤ δ 1 - δ 0 ∧ δ 1 - δ 0 ≤ m := by
  refine ⟨H.nonneg 0 hq, ?_⟩
  rw [H.zero, sub_zero]
  exact H.plaque_rank le_rfl hq hc

end Flags

section Summation

/-- Strictly decreasing positive weights turn nonnegative cumulative
deficits into a nonnegative total deficit. A vanishing total forces every
cumulative deficit to vanish. Individual differences may have either sign. -/
theorem weighted_deficit {q : ℕ} {χ D : ℕ → ℝ}
    (hp : ∀ i, 1 ≤ i → i ≤ q → 0 < χ i)
    (hd : ∀ i, 1 ≤ i → i < q → χ (i+1) < χ i)
    (h0 : D 0 = 0) (hD : ∀ i, 1 ≤ i → i ≤ q → 0 ≤ D i) :
    let gap := ∑ j ∈ Finset.range q, χ (j+1) * (D (j+1) - D j)
    0 ≤ gap ∧ (gap = 0 ↔ ∀ j, j < q → D (j+1) = 0) := by
  let a j := if j < q then χ (j+1) else 0
  have hw (j : ℕ) (hj : j ∈ Finset.range q) : 0 < a j - a (j+1) := by
    have hj' := Finset.mem_range.mp hj
    simp only [a, ite_eq_left hj', sub_pos]
    split
    · exact hd (j+1) (Nat.succ_pos _) (by assumption)
    · exact hp (j+1) (Nat.succ_pos _) hj'
  have hn (j : ℕ) (hj : j ∈ Finset.range q) :
      0 ≤ (a j - a (j+1)) * D (j+1) :=
    mul_nonneg (hw _ hj).le (hD _ (Nat.succ_pos _) (Finset.mem_range.mp hj))
  have he : ∑ j ∈ Finset.range q, χ (j+1) * (D (j+1) - D j) =
      ∑ j ∈ Finset.range q, (a j - a (j+1)) * D (j+1) := by
    have hz := Finset.sum_range_sub (fun i => a i * D i) q
    rw [show a q = 0 from ite_eq_right (lt_irrefl _), h0, zero_mul, mul_zero, sub_zero] at hz
    conv_rhs => rw [← add_zero (∑ j ∈ Finset.range q, (a j - a (j+1)) * D (j+1)), ← hz,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [show a j = χ (j+1) from ite_eq_left (Finset.mem_range.mp hj)]
    ring
  dsimp only
  rw [he]
  refine ⟨Finset.sum_nonneg hn, ?_⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg hn]
  exact ⟨fun h j hj => (mul_eq_zero.mp (h j (Finset.mem_range.mpr hj))).resolve_left
      (hw j (Finset.mem_range.mpr hj)).ne',
    fun h j hj => by rw [h j (Finset.mem_range.mp hj), mul_zero]⟩

end Summation

section Entropy
variable {X : Type} [MetricSpace X] [MeasurableSpace X] [StandardBorelSpace X]
    [BorelSpace X] [SecondCountableTopology X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ X} {L : ℕ → Label X}
    {q : ℕ} {χ δ : ℕ → ℝ} {m : ℕ → ℕ}

/-- A Ruelle-type bound and its equality case for a flag with local charts.
Only cumulative rank bounds enter the proof. The theorem does not assume
or deduce the separate upper bounds for all intermediate increments. -/
theorem FlagFormula.ruelle_of_charts (H : FlagFormula μ T L q χ δ)
    (hp : ∀ i, 1 ≤ i → i ≤ q → 0 < χ i)
    (hd : ∀ i, 1 ≤ i → i < q → χ (i+1) < χ i)
    (hc : ∀ i, 1 ≤ i → i ≤ q → ∃ᶠ x in ae μ,
      PlaqueChartsAt (L i) id (∑ j ∈ Finset.range i, m (j+1)) x) :
    let R := ∑ j ∈ Finset.range q, χ (j+1) * m (j+1)
    ksEntropy μ T ≤ (R : EReal) ∧
      (ksEntropy μ T = (R : EReal) ↔ ∀ j, j < q → δ (j+1) - δ j = m (j+1)) := by
  let D (i : ℕ) : ℝ := (∑ j ∈ Finset.range i, m (j+1) : ℕ) - δ i
  have h0 : D 0 = 0 := by simp [D, H.zero]
  have hD (i : ℕ) (hi : 1 ≤ i) (hiq : i ≤ q) : 0 ≤ D i :=
    sub_nonneg.mpr (H.plaque_rank hi hiq (hc i hi hiq))
  have hstep (i : ℕ) : D (i+1) - D i = m (i+1) - (δ (i+1) - δ i) := by
    simp only [D, Finset.sum_range_succ, Nat.cast_add]
    ring
  obtain ⟨hgap, heq⟩ := weighted_deficit hp hd h0 hD
  simp_rw [hstep, mul_sub (χ _) (↑(m _)), Finset.sum_sub_distrib] at hgap heq
  dsimp only
  rw [H.total, EReal.coe_le_coe_iff, EReal.coe_eq_coe_iff]
  refine ⟨sub_nonneg.mp hgap, ?_⟩
  rw [eq_comm, ← sub_eq_zero, heq]
  constructor
  · intro h j hj
    have hz : D j = 0 := by
      cases j with
      | zero => exact h0
      | succ j => exact h j (Nat.lt_trans (Nat.lt_succ_self _) hj)
    have he := hstep j
    rw [h j hj, hz, sub_zero] at he
    exact (sub_eq_zero.mp he.symm).symm
  · intro h j hj
    calc
      D (j+1) = ∑ i ∈ Finset.range (j+1), (D (i+1) - D i) := by
        rw [Finset.sum_range_sub, h0, sub_zero]
      _ = 0 := Finset.sum_eq_zero fun i hi => by
        rw [hstep i, h i ((Finset.mem_range.mp hi).trans_le hj), sub_self]

end Entropy

section Factor
variable {Z Y : Type} [MetricSpace Z] [MetricSpace Y] [MeasurableSpace Z]
    [BorelSpace Z] [SecondCountableTopology Z] [StandardBorelSpace Z]
    [MeasurableSpace Y] [BorelSpace Y] {μ : Measure Z} [IsProbabilityMeasure μ]
    {T : Z ≃ Z} {g : Y ≃ Y} {π : Z → Y} {U : Label Z} {m : ℕ} {ρ ε η d : ℝ}

/-- A local parametrization of the contracting set of past orbits. The
condition only involves the metric dynamics of one factor. -/
def ContractingChartAt (g : Y ≃ Y) (ρ : ℝ) (m : ℕ) (x : Y) : Prop :=
  ∃ (φ : (Fin m → ℝ) → Y) (K : ℝ≥0) (S : Set (Fin m → ℝ)),
    LipschitzOnWith K φ S ∧ φ '' S ∈ 𝓝[contracting g ρ x] x

/-- A 1-Lipschitz factor sends a sufficiently small part of a subordinate
plaque into the factor's contracting set. The size of the smaller part
does not have to be uniform in the centre. -/
theorem rank_of_contracting_charts (hπ : LipschitzWith 1 π)
    (hsemi : Function.Semiconj π T.symm g.symm) (hρ : 0 < ρ) (hlt : ρ < 1)
    (hη : 0 < η) (hc : ContractsPast g η ρ) (hU : LocallySubordinate μ T ε ρ U.l)
    (hex : ∀ᵐ z ∂μ, Exact ((U.law μ z).map π) d)
    (hchart : ∃ᶠ z in ae μ, ContractingChartAt g ρ m (π z)) : d ≤ m := by
  apply projected_rank hπ.continuous.measurable hex
  refine (hchart.and_eventually hU).mono fun z hz => ?_
  obtain ⟨⟨φ, K, S, hl, hs⟩, _, _, _, hsub⟩ := hz
  apply PlaqueChartsAt.of_single hl
  have ht : Tendsto π (𝓝[{w | U.l w = U.l z}] z) (𝓝[contracting g ρ (π z)] (π z)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hπ.continuous.continuousWithinAt, ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z hη)]
      with w hw hnear
    apply hc
    intro n
    rw [← hsemi.iterate_right n z, ← hsemi.iterate_right n w]
    have hbound := hπ.dist_le_mul_of_le ((hsub hw).1 n)
    rw [NNReal.coe_one, one_mul] at hbound
    exact hbound.trans_lt
      ((mul_le_of_le_one_right dist_nonneg (pow_le_one₀ hρ.le hlt.le)).trans_lt
        ((dist_comm z w).trans_lt (Metric.mem_ball.mp hnear)))
  exact ht hs

end Factor

section Product
variable {X Y : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {f : X ≃ X} {g : Y ≃ Y} {μ : Measure (X × Y)} [IsProbabilityMeasure μ]
    {ρf ρs εf εs : ℝ} {r t : ℕ}

/-- **Separate rank bounds for an ergodic joining.** Here the relevant
ranks are those of local contracting sets for the inverse maps, which
may be much smaller than the dimensions of the ambient factors. -/
theorem product_rank (hT : Ergodic (f.prodCongr g) μ)
    (he : 0 < εf) (he' : 0 < εs) (hρ : 0 < ρf) (hsep : ρf < ρs) (hlt : ρs < 1)
    (hfwd : ∀ x y, ρf * dist (f x) (f y) ≤ dist x y)
    (hgwd : ∀ x y, ρs * dist (g x) (g y) ≤ dist x y)
    (hc : ContractsPast f εf ρf) (hd : ContractsPast g εs ρs)
    (hX : ∃ᶠ z in ae μ, ContractingChartAt f ρf r z.1)
    (hY : ∃ᶠ z in ae μ, ContractingChartAt g ρs t z.2) :
    let χ₁ := -Real.log ρf
    let χ₂ := -Real.log ρs
    ∃ F U h s, Formula μ f g εf εs ρf ρs F U h s ∧
      let γ₁ := (h - s) / χ₁
      let γ₂ := s / χ₂
      0 ≤ γ₁ ∧ γ₁ ≤ r ∧ 0 ≤ γ₂ ∧ γ₂ ≤ t ∧
      h = χ₁ * γ₁ + χ₂ * γ₂ ∧ h ≤ χ₁ * r + χ₂ * t ∧
      (h = χ₁ * r + χ₂ * t ↔ γ₁ = r ∧ γ₂ = t) ∧
      (∀ᵐ z ∂μ, Exact (F.law μ z) γ₁ ∧ Exact (U.law μ z) (γ₁ + γ₂) ∧
        Exact ((F.law μ z).map Prod.fst) γ₁ ∧ Exact ((U.law μ z).map Prod.snd) γ₂) := by
  obtain ⟨F, U, h, s, H, hf, hs, _, _, hsum, _, _, _, _, _, _, hex⟩ :=
    product_bounds hT he he' hρ hsep hlt hfwd hgwd hc hd
  have hr := rank_of_contracting_charts (U := F) LipschitzWith.prod_fst (fun _ => rfl)
    hρ (hsep.trans hlt) he hc H.fastSub (hex.mono fun _ hx => hx.2.2.1) hX
  have ht := rank_of_contracting_charts (U := U) LipschitzWith.prod_snd (fun _ => rfl)
    (hρ.trans hsep) hlt he' hd H.fullSub (hex.mono fun _ hx => hx.2.2.2) hY
  have hf' := neg_pos.mpr (Real.log_neg hρ (hsep.trans hlt))
  have hs' := neg_pos.mpr (Real.log_neg (hρ.trans hsep) hlt)
  have ha := mul_le_mul_of_nonneg_left hr hf'.le
  have hb := mul_le_mul_of_nonneg_left ht hs'.le
  refine ⟨F, U, h, s, H, hf, hr, hs, ht, hsum, hsum.trans_le (add_le_add ha hb), ?_, hex⟩
  constructor
  · intro hsat
    constructor
    · exact le_antisymm hr ((mul_le_mul_iff_right₀ hf').mp (by linarith only [hsum, hsat, hb]))
    · exact le_antisymm ht ((mul_le_mul_iff_right₀ hs').mp (by linarith only [hsum, hsat, ha]))
  · rintro ⟨h₁, h₂⟩
    rwa [h₁, h₂] at hsum

end Product

end InvariantGraphs.LedrappierYoung
