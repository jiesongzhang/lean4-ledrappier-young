import LedrappierYoung.ProjectedChords
import LedrappierYoung.ChartDerivative
import LedrappierYoung.NormedCoordinate

/-!
# Transverse coordinates and rates from local derivative bounds

The block spaces can depend on the patch and the tolerance. Only the
dimension of the middle space enters the entropy bound. The overlap
condition can be tested on a larger relation than the coarse leaf.
-/

open MeasureTheory Metric Set SmoothDynamics.FastLeaves

namespace LedrappierYoung

variable {X : Type} [MetricSpace X] [MeasurableSpace X] {T : X ≃ X} {A : Set X}
    {pairs coarse : X → X → Prop} {m : ℕ} {τ χ σ f ν l : ℝ}

/-- One family of charts at a specified tolerance, with arbitrary
finite-dimensional real block norms. -/
inductive HasCharts (T : X ≃ X) (A : Set X) (pairs : X → X → Prop) (m : ℕ)
    (l χ ν η g δ ε : ℝ) : Prop where
  | mk {S W V : Type} [NormedAddCommGroup S] [NormedAddCommGroup W] [NormedAddCommGroup V]
      [NormedSpace ℝ S] [NormedSpace ℝ W] [NormedSpace ℝ V]
      [FiniteDimensional ℝ S] [FiniteDimensional ℝ W] [FiniteDimensional ℝ V]
      [MeasurableSpace S] [MeasurableSpace W] [MeasurableSpace V]
      [BorelSpace S] [BorelSpace W] [BorelSpace V]
      {G : MovingChart X S W V} {M : ℝ} {C : X → ℝ}
      (hrank : Module.finrank ℝ W = m) (H : G.Atlas T A pairs g η M C)
      (D : G.DerivativeBlocks A l χ ν δ ε)

/-- Chart choices are made after choosing the exponent tolerances.
The patch itself and the comparison relation stay fixed. -/
def DerivativePatch (T : X ≃ X) (A : Set X) (pairs : X → X → Prop) (m : ℕ)
    (l χ ν f : ℝ) : Prop :=
  ∀ η g δ ε : ℝ, 0 < η → f + η ≤ g → g < l → 0 < δ → 0 < ε →
    HasCharts T A pairs m l χ ν η g δ ε

/-- A tracked pair in a negative slow gap automatically contracts
at every rate below the middle exponent. The target cutoff σ can be
positive. Only this one choice of margins is needed at the endpoint. -/
theorem DerivativePatch.contracts [CompactSpace X] (P : DerivativePatch T A pairs m l χ ν f)
    (hν : ν < 0) (hσ : σ < χ) (hχ : 0 < χ) (hf : χ < f) (hl : f < l)
    {x y : X} (hx : x ∈ A) (hy : y ∈ A) (hp : pairs x y) : y ∈ leaf T σ x := by
  obtain ⟨t, ht, ht'⟩ := exists_between hν
  obtain ⟨a, ha, ha'⟩ := exists_between (max_lt hσ hχ)
  obtain ⟨b, hb, hb'⟩ := exists_between hf
  obtain ⟨η, g, r, δ, ε, h⟩ := MovingChart.band_rate_margins ht
    (ht'.trans ((le_max_right _ _).trans_lt ha)) ha' hb hb' hl
  have hgl : g < l := h.weight_gap.trans (neg_lt_neg_iff.mp
    (Real.exp_lt_exp.mp ((lt_add_of_pos_right _ h.error_pos).trans_le h.fast)))
  obtain ⟨_, H, D⟩ := P η g δ ε h.loss_pos h.gain hgl h.band_pos h.error_pos
  rename_i G _ C _
  have htxy : y ∈ leaf T t x := by
    refine mem_iff_exp_bound.mpr ⟨0, ht', diam (univ : Set X), diam_nonneg,
      .of_forall fun n => ?_⟩
    rw [neg_zero, zero_mul, Real.exp_zero, mul_one]
    exact dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)
  have hd := (H.chord (.of_derivative h D) hx (H.native x hx)
    (H.include_stay hx hy hp (H.self hy)) htxy).1
  have hc := zero_le_one.trans (H.size.trans (H.distortion x))
  refine mem_iff_exp_bound.mpr ⟨a, (le_max_left _ _).trans_lt ha,
    C x * dist (G.read x 0 x) (G.read x 0 y), mul_nonneg hc dist_nonneg,
    .of_forall fun n => (hd n).trans_eq ?_⟩
  rw [mul_right_comm, scale, mul_comm (-a)]

/-- The comparison pairs used for chart overlap need only contain
the coarse pairs on which the estimates will be applied. -/
theorem RateBand.of_derivative (P : DerivativePatch T A pairs m l χ ν f)
    (hν : ν < τ) (hχ : τ < χ) (hf : σ < f) (hl : f < l)
    (hsub : ∀ x ∈ A, ∀ y ∈ A, coarse x y → pairs x y)
    (hleaf : ∀ x ∈ A, ∀ y ∈ A, coarse x y → y ∈ leaf T τ x) :
    RateBand T A coarse m χ σ f := by
  intro a b _ ha hb hb'
  obtain ⟨u, hu, hu'⟩ := exists_between (max_lt hχ ha)
  obtain ⟨η, g, r, δ, ε, h⟩ := MovingChart.band_rate_margins hν
    ((le_max_left _ _).trans_lt hu) hu' hb (hb'.trans hf) hl
  have hgl : g < l := h.weight_gap.trans (neg_lt_neg_iff.mp
    (Real.exp_lt_exp.mp ((lt_add_of_pos_right _ h.error_pos).trans_le h.fast)))
  obtain ⟨hrank, H, D⟩ := P η g δ ε h.loss_pos h.gain hgl h.band_pos h.error_pos
  rename_i G M C
  have H' : G.Atlas T A coarse g η M C :=
    { H with
      shared := fun x hx y hy hxy => H.shared x hx y hy (hsub x hx y hy hxy)
      overlap := fun x hx y hy hxy => H.overlap x hx y hy (hsub x hx y hy hxy) }
  have hc := H'.coordinate (.of_derivative h D)
    (hχ.trans (hb.trans (hb'.trans hf))) h.gain hleaf
  obtain ⟨π, B, hm, hp, hB, h₁, hd⟩ := finite_coordinate hrank hc
  refine ⟨π, B, hm, hp, hB, h₁, fun x hx y hy hxy => ?_⟩
  exact (hd x hx y hy hxy).weaken (h₁ x) dist_nonneg le_rfl
    ((le_max_right _ _).trans hu.le) le_rfl

end LedrappierYoung
