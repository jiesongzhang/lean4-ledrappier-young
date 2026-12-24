import LedrappierYoung.NormalizedAtlas
import LedrappierYoung.AtlasLoss
import LedrappierYoung.DerivativePatch

/-!
# The chart criterion from two-sided rates and raw local maps

For each tolerance we construct smaller radii on an invariant conull
set. On any reference family obeying the raw tracking test this supplies
the previous atlas hypotheses together with all derivative estimates.
-/

open MeasureTheory Metric Set

namespace LedrappierYoung

variable {X S W V : Type} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup S] [NormedAddCommGroup W] [NormedAddCommGroup V]
    [InnerProductSpace ℝ S] [InnerProductSpace ℝ W] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ S] [FiniteDimensional ℝ W] [FiniteDimensional ℝ V]
    {T : X ≃ X} {U Y : Set X} {A P : X → S ≃L[ℝ] S}
    {D Q : X → W ≃L[ℝ] W} {H R : X → V ≃L[ℝ] V} {J r : X → ℝ}
    {c b σ ξ χ l ν δ η ε α K M : ℝ}

local notation "E" => S × W × V

variable {d : X → Set X} {p : X → X → S × W × V} {f : X → S × W × V → S × W × V}
    [MetricSpace X] [MeasurableSpace S] [MeasurableSpace W] [MeasurableSpace V]
    [BorelSpace S] [BorelSpace W] [BorelSpace V] {C : X → ℝ} {B θ g : ℝ}

/-- The working ball has radius four for every centre, time and
tolerance. The raw size test is allowed to depend on the tolerance. -/
theorem RawCharts.construct_domains [IsFiniteMeasure μ] {Hcost : X → ℝ}
    (G : RawCharts T U d p f D H C B θ)
    (F : VariableDerivative T U f A D H Hcost M α)
    (ht : MeasurePreserving T μ μ) (hi : MeasurePreserving T.symm μ μ)
    (hu : MeasurableSet U) (hf : ∀ᵐ x ∂μ, x ∈ U) (hv : ∀ x, T x ∈ U ↔ x ∈ U)
    (GS : BlockGrowth T U A c σ K) (GW : BlockGrowth T U D (-χ) 0 K)
    (GV : BlockGrowth T U H b ξ K) (hfast : c + σ < -l) (hslow : -ν < b - ξ)
    (hd : 0 < δ) (he : 0 < ε) (hl : θ < η) :
    ∃ (Y : Set X) (r : X → ℝ), Y ⊆ U ∧ MeasurableSet Y ∧ (∀ᵐ x ∂μ, x ∈ Y) ∧
      (∀ x, T x ∈ Y ↔ x ∈ Y) ∧ Measurable r ∧ (∀ x, 0 < r x) ∧ (∀ x, r x ≤ 1) ∧
      (∀ x ∈ Y, Hcost x * r x ≤ 1) ∧
      (∀ x, |Real.log (r (T x)) - Real.log (r x)| ≤ η / 2) ∧
      (∀ x ∈ Y, Follows T d p r x x) ∧
      ∀ (Z : Set X) (z : X → X) (pairs : X → X → Prop), MeasurableSet Z →
        Measurable z → MapsTo z Z Y → (∀ x ∈ Z, Follows T d p r (z x) x) →
        (∀ x ∈ Z, ∀ y ∈ Z, pairs x y → z x = z y) →
        ∃ L : MovingChart X S W V, (∀ x n, L.K x n = closedBall 0 4) ∧
          (∀ g ≥ 0, L.Atlas T Z pairs g η B (fun x => 4 / r (z x)^2 * C (z x))) ∧
          L.DerivativeBlocks Z l χ ν δ ε ∧
          ∀ x ∈ Z, ∀ n : ℕ, let y := T.symm^[n] (z x)
            ∀ a ∈ d y, ‖p y a‖ ≤ (r y)^2 / 4 → a ∈ L.domain x n := by
  obtain ⟨t, ht₀, h⟩ := exists_between (lt_min (half_pos hd)
    (lt_min (half_pos (sub_pos.mpr hl))
      (lt_min (half_pos (sub_pos.mpr hfast)) (half_pos (sub_pos.mpr hslow)))))
  simp only [lt_min_iff] at h
  obtain ⟨Y, J, r, P, Q, R, hY, L, hcost, herr, hP, hQ, hR⟩ :=
    normal_blocks_variable F.cost ht hi hu hf hv GS GW GV ht₀ ht₀ F.size F.exponent he
  refine ⟨Y, r, hY, L.patch, L.full, L.invariant, L.measurable, L.pos, L.small, hcost,
    fun x => (L.slow x).trans (by linarith [G.loss]),
    fun _ hx => L.follows_self (fun _ hy => G.origin _ (hY hy)) hx, ?_⟩
  intro Z z pairs hZ hm hz htrack hsame
  refine ⟨normalChart T z d p f D H P Q R, fun _ _ => rfl, fun g hg => ?_, ?_, ?_⟩
  · exact (G.atlas hY L hP hQ hR ht₀.le hg hZ hm hz htrack hsame).increase (by linarith)
  · exact F.blocks hY L herr hP hQ hR (by linarith) (by linarith) (by linarith) hz
  · intro x hx n y a ha hv
    refine ⟨ha, ?_⟩
    rw [Set.mem_ofPred_eq, mem_closedBall, dist_zero_right]
    exact (normalized_unit L hP hQ hR (L.mem (hz hx) n) hv).trans (by norm_num)

theorem RawCharts.construct_variable [IsFiniteMeasure μ] {Hcost : X → ℝ}
    (G : RawCharts T U d p f D H C B θ)
    (F : VariableDerivative T U f A D H Hcost M α)
    (ht : MeasurePreserving T μ μ) (hi : MeasurePreserving T.symm μ μ)
    (hu : MeasurableSet U) (hf : ∀ᵐ x ∂μ, x ∈ U) (hv : ∀ x, T x ∈ U ↔ x ∈ U)
    (GS : BlockGrowth T U A c σ K) (GW : BlockGrowth T U D (-χ) 0 K)
    (GV : BlockGrowth T U H b ξ K) (hfast : c + σ < -l) (hslow : -ν < b - ξ)
    (hd : 0 < δ) (he : 0 < ε) (hl : θ < η) :
    ∃ (Y : Set X) (r : X → ℝ), Y ⊆ U ∧ MeasurableSet Y ∧ (∀ᵐ x ∂μ, x ∈ Y) ∧
      (∀ x, T x ∈ Y ↔ x ∈ Y) ∧ Measurable r ∧ (∀ x, 0 < r x) ∧ (∀ x, r x ≤ 1) ∧
      (∀ x ∈ Y, Hcost x * r x ≤ 1) ∧
      (∀ x, |Real.log (r (T x)) - Real.log (r x)| ≤ η / 2) ∧
      (∀ x ∈ Y, Follows T d p r x x) ∧
      ∀ (Z : Set X) (z : X → X) (pairs : X → X → Prop), MeasurableSet Z →
        Measurable z → MapsTo z Z Y → (∀ x ∈ Z, Follows T d p r (z x) x) →
        (∀ x ∈ Z, ∀ y ∈ Z, pairs x y → z x = z y) →
        ∃ L : MovingChart X S W V, (∀ x n, L.K x n = closedBall 0 4) ∧
          (∀ g ≥ 0, L.Atlas T Z pairs g η B (fun x => 4 / r (z x)^2 * C (z x))) ∧
          L.DerivativeBlocks Z l χ ν δ ε := by
  obtain ⟨Y, r, hY, h₁, h₂, h₃, hr, hp, hs, hcost, hlog, hn, charts⟩ :=
    G.construct_domains F ht hi hu hf hv GS GW GV hfast hslow hd he hl
  refine ⟨Y, r, hY, h₁, h₂, h₃, hr, hp, hs, hcost, hlog, hn, ?_⟩
  intro Z z pairs hZ hm hz htrack hsame
  obtain ⟨L, hball, ha, hD, _⟩ := charts Z z pairs hZ hm hz htrack hsame
  exact ⟨L, hball, ha, hD⟩

/-- The uniform-coefficient version of the chart construction. -/
theorem RawCharts.construct [IsFiniteMeasure μ]
    (G : RawCharts T U d p f D H C B θ) (F : RawDerivative U f A D H M α)
    (ht : MeasurePreserving T μ μ) (hi : MeasurePreserving T.symm μ μ)
    (hu : MeasurableSet U) (hf : ∀ᵐ x ∂μ, x ∈ U) (hv : ∀ x, T x ∈ U ↔ x ∈ U)
    (GS : BlockGrowth T U A c σ K) (GW : BlockGrowth T U D (-χ) 0 K)
    (GV : BlockGrowth T U H b ξ K) (hfast : c + σ < -l) (hslow : -ν < b - ξ)
    (hd : 0 < δ) (he : 0 < ε) (hl : θ < η) :
    ∃ (Y : Set X) (r : X → ℝ), Y ⊆ U ∧ MeasurableSet Y ∧ (∀ᵐ x ∂μ, x ∈ Y) ∧
      (∀ x, T x ∈ Y ↔ x ∈ Y) ∧ Measurable r ∧ (∀ x, 0 < r x) ∧ (∀ x, r x ≤ 1) ∧
      (∀ x, |Real.log (r (T x)) - Real.log (r x)| ≤ η / 2) ∧
      (∀ x ∈ Y, Follows T d p r x x) ∧
      ∀ (Z : Set X) (z : X → X) (pairs : X → X → Prop), MeasurableSet Z →
        Measurable z → MapsTo z Z Y → (∀ x ∈ Z, Follows T d p r (z x) x) →
        (∀ x ∈ Z, ∀ y ∈ Z, pairs x y → z x = z y) →
        ∃ L : MovingChart X S W V, (∀ x n, L.K x n = closedBall 0 4) ∧
          (∀ g ≥ 0, L.Atlas T Z pairs g η B (fun x => 4 / r (z x)^2 * C (z x))) ∧
          L.DerivativeBlocks Z l χ ν δ ε := by
  obtain ⟨Y, r, hY, h₁, h₂, h₃, hr, hp, hs, _, hrest⟩ :=
    G.construct_variable F.toVariable ht hi hu hf hv GS GW GV hfast hslow hd he hl
  exact ⟨Y, r, hY, h₁, h₂, h₃, hr, hp, hs, hrest⟩

end LedrappierYoung
