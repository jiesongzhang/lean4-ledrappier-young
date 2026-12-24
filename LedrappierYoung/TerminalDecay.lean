import LedrappierYoung.MetricTracking
import LedrappierYoung.LocalLyapunov

/-!
# Backward decay at the last positive band

For a negative slow cutoff, compactness places every pair on the coarse
leaf. The two members of a tracked pair share charts based at the first
point. The unit bound on their initial coordinates gives an exponential
decay estimate with a prefactor depending only on this reference point.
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

/-- The terminal estimate applies to every point following a regular
reference, even when the point itself lies outside the regular set. -/
theorem RawCharts.terminal_decay_variable [IsFiniteMeasure μ] [CompactSpace X]
    [BorelSpace X] {τ a a' t ζ : ℝ}
    {Hcost : X → ℝ}
    (G : ∀ θ > 0, ∃ C, RawCharts T U d p f D H C B θ)
    (F : VariableDerivative T U f A D H Hcost M α)
    (ht : MeasurePreserving T μ μ) (hi : MeasurePreserving T.symm μ μ)
    (hu : MeasurableSet U) (hf : ∀ᵐ x ∂μ, x ∈ U) (hv : ∀ x, T x ∈ U ↔ x ∈ U)
    (GS : BlockGrowth T U A c σ K) (GW : BlockGrowth T U D (-χ) 0 K)
    (GV : BlockGrowth T U H b ξ K) (hfast : c + σ < -l) (hslow : -ν < b - ξ)
    (hν : ν < τ) (ha : τ < a) (hχ : a < χ) (hχ₀ : 0 < χ)
    (hb : χ < a') (ht' : a' < t) (hl : t < l) (hζ : 0 < ζ) (htau : τ < 0) :
    ∃ (Y : Set X) (r C : X → ℝ), Y ⊆ U ∧ MeasurableSet Y ∧ (∀ᵐ x ∂μ, x ∈ Y) ∧
      (∀ x, T x ∈ Y ↔ x ∈ Y) ∧ Measurable r ∧ (∀ x, 0 < r x) ∧ (∀ x, r x ≤ 1) ∧
      (∀ x ∈ Y, Hcost x * r x ≤ 1) ∧
      (∀ x, |Real.log (r (T x)) - Real.log (r x)| ≤ ζ) ∧
      Measurable C ∧ (∀ x, 1 ≤ C x) ∧
      ∀ x ∈ Y, ∀ y : X, Follows T d p r x y → ∀ n : ℕ,
        dist (T.symm^[n] x) (T.symm^[n] y) ≤ C x * scale (-a) n := by
  obtain ⟨η, g, k, δ, ε, hm⟩ := MovingChart.band_rate_margins hν ha hχ hb ht' hl
  have hg : 0 ≤ g := by linarith only [hm.gain, hm.loss_pos, hχ₀, hb, ht']
  let w := min η ζ
  have hw : 0 < w := lt_min hm.loss_pos hζ
  have hwη : w ≤ η := min_le_left _ _
  obtain ⟨C, HC⟩ := G (w / 2) (half_pos hw)
  obtain ⟨Y, r, hY, hY₁, hY₂, hY₃, hr, hp, hs, hcost, hlog, hn, charts⟩ :=
    HC.construct_variable (η := w) F ht hi hu hf hv GS GW GV hfast hslow
      hm.band_pos hm.error_pos (half_lt_self hw)
  obtain ⟨_, _, hbase, _⟩ := charts Y id Eq hY₁ measurable_id (fun _ h => h)
    hn (fun _ _ _ _ h => h)
  have h₀ := hbase g hg
  let C₀ (x : X) := 4 / r x ^ 2 * C x
  have hC (x) : 1 ≤ C₀ x := h₀.size.trans (h₀.distortion x)
  refine ⟨Y, r, fun x => 2 * C₀ x, hY, hY₁, hY₂, hY₃, hr, hp, hs, hcost,
    fun x => (hlog x).trans ((half_lt_self hw).le.trans (min_le_right _ _)),
    measurable_const.mul h₀.distortion_meas, fun x => by linarith only [hC x], ?_⟩
  intro x hx y hy n
  have hz : MeasurableSet ({x, y} : Set X) := (measurableSet_singleton y).insert x
  have htrack : ∀ u ∈ ({x, y} : Set X), Follows T d p r x u := by
    intro u hu'
    rcases mem_insert_iff.mp hu' with rfl | hu'
    · exact hn _ hx
    · rwa [mem_singleton_iff.mp hu']
  obtain ⟨L, _, hL, hD⟩ := charts {x, y} (fun _ => x) (fun _ _ => True) hz
    measurable_const (fun _ _ => hx) htrack (fun _ _ _ _ _ => rfl)
  have H := (hL g hg).increase hwη
  have hx' : x ∈ ({x, y} : Set X) := mem_insert _ _
  have hy' : y ∈ ({x, y} : Set X) := mem_insert_of_mem _ (mem_singleton _)
  have hleaf : y ∈ leaf T τ x := by
    refine mem_iff_exp_bound.mpr ⟨0, htau, diam (univ : Set X), diam_nonneg,
      .of_forall fun j => ?_⟩
    rw [neg_zero, zero_mul, Real.exp_zero, mul_one]
    exact dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)
  have hd := (H.chord (.of_derivative hm hD) hx' (H.native x hx')
    (H.include_stay hx' hy' trivial (H.self hy')) hleaf).1 n
  have hdist : dist (L.read x 0 x) (L.read x 0 y) ≤ 2 := by
    have hstart : ‖L.read x 0 y‖ ≤ 1 := by
      rw [H.shared x hx' y hy' trivial]
      exact H.start y hy'
    exact (dist_le_norm_add_norm _ _).trans ((add_le_add (H.start x hx') hstart).trans
      (by norm_num : (1 : ℝ) + 1 ≤ 2))
  refine hd.trans ((mul_le_mul_of_nonneg_left hdist
    (mul_nonneg (zero_le_one.trans (hC x)) (scale_pos _ _).le)).trans_eq ?_)
  ring

end LedrappierYoung
