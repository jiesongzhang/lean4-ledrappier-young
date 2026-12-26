import LedrappierYoung.ChartConstruction
import LedrappierYoung.FastDisks

/-!
# Local fast disks and transverse estimates from two-sided growth

The disk exists at every regular centre on a conull set constructed
for the chosen tolerances. The coordinate estimate applies separately
to pairs tracking a common reference orbit. The original radius test
is explicit so that the two conclusions can be used independently.
-/

open MeasureTheory Metric Set SmoothDynamics.FastLeaves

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

/-- Local disks and transverse coordinates allowing the derivative's Hölder
coefficient to vary with the output chart. A zero middle rate is allowed
since the fast cutoff lies strictly above the upper tolerance. -/
theorem RawCharts.local_estimates_variable_nonneg [IsFiniteMeasure μ] {τ a a' t ζ : ℝ}
    {Hcost : X → ℝ}
    (G : ∀ θ > 0, ∃ C, RawCharts T U d p f D H C B θ)
    (F : VariableDerivative T U f A D H Hcost M α)
    (ht : MeasurePreserving T μ μ) (hi : MeasurePreserving T.symm μ μ)
    (hu : MeasurableSet U) (hf : ∀ᵐ x ∂μ, x ∈ U) (hv : ∀ x, T x ∈ U ↔ x ∈ U)
    (GS : BlockGrowth T U A c σ K) (GW : BlockGrowth T U D (-χ) 0 K)
    (GV : BlockGrowth T U H b ξ K) (hfast : c + σ < -l) (hslow : -ν < b - ξ)
    (hν : ν < τ) (ha : τ < a) (hχ : a < χ) (hχ₀ : 0 ≤ χ)
    (hb : χ < a') (ht' : a' < t) (hl : t < l) (hζ : 0 < ζ) :
    ∃ (Y : Set X) (r C : X → ℝ), Y ⊆ U ∧ MeasurableSet Y ∧ (∀ᵐ x ∂μ, x ∈ Y) ∧
      (∀ x, T x ∈ Y ↔ x ∈ Y) ∧ Measurable r ∧ (∀ x, 0 < r x) ∧ (∀ x, r x ≤ 1) ∧
      (∀ x ∈ Y, Hcost x * r x ≤ 1) ∧
      (∀ x, |Real.log (r (T x)) - Real.log (r x)| ≤ ζ) ∧
      Measurable C ∧
      (∀ x ∈ Y, ∃ j : S → X, j 0 = x ∧
        (∀ s, ‖s‖ ≤ 1 → ∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] (j s)) ≤ B * scale (-t) n) ∧
        ∀ s, ‖s‖ ≤ 1 → ∀ u, ‖u‖ ≤ 1 → dist s u ≤ C x * dist (j s) (j u) ∧
          dist (j s) (j u) ≤ B * dist s u) ∧
      ∀ (Z : Set X) (z : X → X) (pairs : X → X → Prop), MeasurableSet Z →
        Measurable z → MapsTo z Z Y → (∀ x ∈ Z, Follows T d p r (z x) x) →
        (∀ x ∈ Z, ∀ y ∈ Z, pairs x y → z x = z y) →
        (∀ x ∈ Z, ∀ y ∈ Z, pairs x y → y ∈ leaf T τ x) →
        ∃ (π : X → W) (L : X → ℝ), Measurable π ∧ (∀ x, ‖π x‖ ≤ 1) ∧
          Measurable L ∧ (∀ x, 1 ≤ L x) ∧
          ∀ x ∈ Z, ∀ y ∈ Z, pairs x y →
            BackwardControl T x y (dist (π x) (π y)) a a' t (L x) := by
  obtain ⟨η, g, k, δ, ε, hm⟩ := MovingChart.band_rate_margins hν ha hχ hb ht' hl
  have hg : 0 ≤ g := by linarith only [hm.gain, hm.loss_pos, hχ₀, hb, ht']
  let w := min η ζ
  have hw : 0 < w := lt_min hm.loss_pos hζ
  have hwη : w ≤ η := min_le_left _ _
  obtain ⟨C, HC⟩ := G (w / 2) (half_pos hw)
  obtain ⟨Y, r, hY, hY₁, hY₂, hY₃, hr, hp, hs, hcost, hlog, hn, charts⟩ :=
    HC.construct_variable (η := w) F ht hi hu hf hv GS GW GV hfast hslow
      hm.band_pos hm.error_pos (half_lt_self hw)
  obtain ⟨L, _, hL, hD⟩ := charts Y id Eq hY₁ measurable_id (fun _ h => h)
    hn (fun _ _ _ _ h => h)
  refine ⟨Y, r, _, hY, hY₁, hY₂, hY₃, hr, hp, hs, hcost,
    fun x => (hlog x).trans ((half_lt_self hw).le.trans (min_le_right _ _)),
    (hL g hg).distortion_meas, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, hj, hdist, hbilip, _⟩ :=
      ((hL g hg).increase hwη).disk (.of_derivative hm hD) hm.gain hx
    exact ⟨j, hj, hdist, hbilip⟩
  · intro Z z pairs hZ hz hmap htrack hsame hleaf
    obtain ⟨L', _, hL', hD'⟩ := charts Z z pairs hZ hz hmap htrack hsame
    exact ((hL' g hg).increase hwη).coordinate (.of_derivative hm hD')
      (ha.trans (hχ.trans (hb.trans ht'))) hm.gain hleaf

/-- Local disks and transverse coordinates allowing the derivative's Hölder
coefficient to vary with the output chart. -/
theorem RawCharts.local_estimates_variable [IsFiniteMeasure μ] {τ a a' t ζ : ℝ}
    {Hcost : X → ℝ}
    (G : ∀ θ > 0, ∃ C, RawCharts T U d p f D H C B θ)
    (F : VariableDerivative T U f A D H Hcost M α)
    (ht : MeasurePreserving T μ μ) (hi : MeasurePreserving T.symm μ μ)
    (hu : MeasurableSet U) (hf : ∀ᵐ x ∂μ, x ∈ U) (hv : ∀ x, T x ∈ U ↔ x ∈ U)
    (GS : BlockGrowth T U A c σ K) (GW : BlockGrowth T U D (-χ) 0 K)
    (GV : BlockGrowth T U H b ξ K) (hfast : c + σ < -l) (hslow : -ν < b - ξ)
    (hν : ν < τ) (ha : τ < a) (hχ : a < χ) (hχ₀ : 0 < χ)
    (hb : χ < a') (ht' : a' < t) (hl : t < l) (hζ : 0 < ζ) :
    ∃ (Y : Set X) (r C : X → ℝ), Y ⊆ U ∧ MeasurableSet Y ∧ (∀ᵐ x ∂μ, x ∈ Y) ∧
      (∀ x, T x ∈ Y ↔ x ∈ Y) ∧ Measurable r ∧ (∀ x, 0 < r x) ∧ (∀ x, r x ≤ 1) ∧
      (∀ x ∈ Y, Hcost x * r x ≤ 1) ∧
      (∀ x, |Real.log (r (T x)) - Real.log (r x)| ≤ ζ) ∧
      Measurable C ∧
      (∀ x ∈ Y, ∃ j : S → X, j 0 = x ∧
        (∀ s, ‖s‖ ≤ 1 → ∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] (j s)) ≤ B * scale (-t) n) ∧
        ∀ s, ‖s‖ ≤ 1 → ∀ u, ‖u‖ ≤ 1 → dist s u ≤ C x * dist (j s) (j u) ∧
          dist (j s) (j u) ≤ B * dist s u) ∧
      ∀ (Z : Set X) (z : X → X) (pairs : X → X → Prop), MeasurableSet Z →
        Measurable z → MapsTo z Z Y → (∀ x ∈ Z, Follows T d p r (z x) x) →
        (∀ x ∈ Z, ∀ y ∈ Z, pairs x y → z x = z y) →
        (∀ x ∈ Z, ∀ y ∈ Z, pairs x y → y ∈ leaf T τ x) →
        ∃ (π : X → W) (L : X → ℝ), Measurable π ∧ (∀ x, ‖π x‖ ≤ 1) ∧
          Measurable L ∧ (∀ x, 1 ≤ L x) ∧
          ∀ x ∈ Z, ∀ y ∈ Z, pairs x y →
            BackwardControl T x y (dist (π x) (π y)) a a' t (L x) :=
  RawCharts.local_estimates_variable_nonneg G F ht hi hu hf hv GS GW GV hfast hslow
    hν ha hχ hχ₀.le hb ht' hl hζ

/-- Local estimates with a uniform Hölder coefficient. -/
theorem RawCharts.local_estimates [IsFiniteMeasure μ] {τ a a' t : ℝ}
    (G : ∀ θ > 0, ∃ C, RawCharts T U d p f D H C B θ)
    (F : RawDerivative U f A D H M α)
    (ht : MeasurePreserving T μ μ) (hi : MeasurePreserving T.symm μ μ)
    (hu : MeasurableSet U) (hf : ∀ᵐ x ∂μ, x ∈ U) (hv : ∀ x, T x ∈ U ↔ x ∈ U)
    (GS : BlockGrowth T U A c σ K) (GW : BlockGrowth T U D (-χ) 0 K)
    (GV : BlockGrowth T U H b ξ K) (hfast : c + σ < -l) (hslow : -ν < b - ξ)
    (hν : ν < τ) (ha : τ < a) (hχ : a < χ) (hχ₀ : 0 < χ)
    (hb : χ < a') (ht' : a' < t) (hl : t < l) :
    ∃ (Y : Set X) (r C : X → ℝ), Y ⊆ U ∧ MeasurableSet Y ∧ (∀ᵐ x ∂μ, x ∈ Y) ∧
      (∀ x, T x ∈ Y ↔ x ∈ Y) ∧ Measurable r ∧ (∀ x, 0 < r x) ∧ (∀ x, r x ≤ 1) ∧
      Measurable C ∧
      (∀ x ∈ Y, ∃ j : S → X, j 0 = x ∧
        (∀ s, ‖s‖ ≤ 1 → ∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] (j s)) ≤ B * scale (-t) n) ∧
        ∀ s, ‖s‖ ≤ 1 → ∀ u, ‖u‖ ≤ 1 → dist s u ≤ C x * dist (j s) (j u) ∧
          dist (j s) (j u) ≤ B * dist s u) ∧
      ∀ (Z : Set X) (z : X → X) (pairs : X → X → Prop), MeasurableSet Z →
        Measurable z → MapsTo z Z Y → (∀ x ∈ Z, Follows T d p r (z x) x) →
        (∀ x ∈ Z, ∀ y ∈ Z, pairs x y → z x = z y) →
        (∀ x ∈ Z, ∀ y ∈ Z, pairs x y → y ∈ leaf T τ x) →
        ∃ (π : X → W) (L : X → ℝ), Measurable π ∧ (∀ x, ‖π x‖ ≤ 1) ∧
          Measurable L ∧ (∀ x, 1 ≤ L x) ∧
          ∀ x ∈ Z, ∀ y ∈ Z, pairs x y →
            BackwardControl T x y (dist (π x) (π y)) a a' t (L x) := by
  obtain ⟨Y, r, C, hY, h₁, h₂, h₃, hr, hp, hs, _, _, hrest⟩ :=
    RawCharts.local_estimates_variable G F.toVariable ht hi hu hf hv GS GW GV hfast hslow
      hν ha hχ hχ₀ hb ht' hl zero_lt_one
  exact ⟨Y, r, C, hY, h₁, h₂, h₃, hr, hp, hs, hrest⟩

end LedrappierYoung
