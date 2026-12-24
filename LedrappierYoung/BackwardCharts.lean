import LedrappierYoung.BackwardWindow
import LedrappierYoung.WindowBound

/-!
# Finite windows from backward contraction on large sets

The chart may change with the width of the band around χ. At fixed
width the constants on large sets can grow arbitrarily as their measure
tends to one. The sections are only compared within coarse plaques.
-/

open MeasureTheory Filter Set InvariantGraphs

namespace LedrappierYoung

variable {X : Type} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ X} {L F : Label X} {m : ℕ} {χ a b f p t : ℝ} {U E : Set X}
    {coarse fine : X → X → Prop}

/-- The gap to the fast error rate f is fixed as a and b approach χ.
The chart is only required to distinguish fine classes within coarse ones. -/
def BackwardCharts (μ : Measure X) (T : X ≃ X) (U : Set X)
    (coarse fine : X → X → Prop) (m : ℕ) (χ : ℝ) : Prop :=
  ∃ f > χ, ∀ a b : ℝ, 0 < a → a < χ → χ < b → b < f →
    ∃ π : X → Fin m → ℝ, Measurable π ∧ (∀ x, ‖π x‖ ≤ 1) ∧
      (∀ x ∈ U, ∀ y ∈ U, fine x y → π x = π y) ∧
      (∀ x ∈ U, ∀ y ∈ U, coarse x y → π x = π y → fine x y) ∧
      ∀ β > (0 : ℝ), ∃ (K : Set X) (C : ℝ), MeasurableSet K ∧ μ.real Kᶜ < β ∧
        1 ≤ C ∧ ∀ x ∈ K, x ∈ U → ∀ y ∈ K, y ∈ U → coarse x y →
          BackwardControl T x y (dist (π x) (π y)) a b f C

private def OnBlocks (μ : Measure X) (T : X ≃ X) (L : Label X) (π : X → Fin m → ℝ)
    (a b f : ℝ) : Prop :=
  ∀ β > (0 : ℝ), ∃ (K : Set X) (C : ℝ), MeasurableSet K ∧ μ.real Kᶜ < β ∧
    1 ≤ C ∧ ∀ x ∈ K, ∀ y ∈ K, L.l x = L.l y →
      BackwardControl T x y (dist (π x) (π y)) a b f C

variable {π : X → Fin m → ℝ}

private theorem OnBlocks.tracking (H : OnBlocks μ T L π a b f)
    (back : ∀ x y, L.l (T x) = L.l (T y) → L.l x = L.l y)
    (ha : 0 < a) (hab : a ≤ b) (hbf : b < f) (ht : 0 < t)
    (hp : b + (b - a) * t < p) (hf : p < (f - b) * t) :
    ∀ d > (0 : ℝ), ∀ β > (0 : ℝ), ∃ V : Set X, MeasurableSet V ∧ μ.real Vᶜ < β ∧
      ∀ᶠ n in atTop, ∀ x ∈ V, ∀ y ∈ V, dist (π x) (π y) ≤ scale (-p) n →
      ∀ j < n, T^[j] x ∈ V → T^[j] y ∈ V → L.l (T^[j] x) = L.l (T^[j] y) →
        dist (π (T^[j] x)) (π (T^[j] y)) < d := by
  intro d hd β hβ
  obtain ⟨V, C, hV, hv, hc, h⟩ := H β hβ
  have hc' : 0 < C := lt_of_lt_of_le zero_lt_one hc
  have hb : b < p := lt_of_le_of_lt (le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr hab) ht.le)) hp
  refine ⟨V, hV, hv, ?_⟩
  filter_upwards [balance_scales ha hab hbf ht hp (hb.trans hf)
    (show 0 < C * (C+1) by positivity) hd] with n hn
  obtain ⟨k, hk⟩ := hn
  intro x hx y hy hπ j hj hx' hy' hl
  have hl' : L.l x = L.l y := by
    clear hx' hy' hj
    induction j with
    | zero => exact hl
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at hl
      exact ih (back _ _ hl)
  exact ((h x hx y hy hl').transport hc ((ha.trans_le hab).trans hbf) k
    (h _ hx' _ hy' hl) hπ).trans_lt (hk j hj.le)

variable [IsProbabilityMeasure μ]

private theorem OnBlocks.padded (H : OnBlocks μ T L π a b f)
    (ha : 0 < a) (hab : a ≤ b) (hbf : b < f) (ht : 0 < t)
    (hp : b + (b - a) * t < p) (hf : p < (f - b) * t) {r : ℝ} (hr : 2 * p - b ≤ r) :
    ∃ K : ℕ → Set X, (∀ i, MeasurableSet (K i)) ∧
      ∀ᵐ x ∂μ, ∃ i, x ∈ K i ∧ ∀ᶠ n in atTop, ∀ y ∈ K i, L.l y = L.l x →
        dist y x ≤ scale (-r) n → dist (π y) (π x) < scale (-p) n / 8 := by
  choose K C hK hμ hc h using fun i : ℕ => H (1 / ((i:ℝ) + 1)) (by positivity)
  refine ⟨K, hK, ae_of_large_sets fun β hβ => ?_⟩
  obtain ⟨i, hi⟩ := exists_nat_one_div_lt hβ
  refine ⟨K i, (hμ i).trans hi, ae_of_all _ fun x hx => ⟨i, hx, ?_⟩⟩
  have hc' : 0 < C i := lt_of_lt_of_le zero_lt_one (hc i)
  filter_upwards [pad_scales ha hab hbf ht hp hf hr
    (show 0 < C i * (C i+1) by positivity)] with n hn
  obtain ⟨k, hk⟩ := hn
  intro y hy hl hd
  exact ((h i y hy x hx hl).padding (hc i) k hd).trans_lt hk

/-- Transport the block estimates to labels on a conull set. -/
theorem BackwardCharts.windows (H : BackwardCharts μ T U coarse fine m χ) (hχ : 0 < χ)
    (hE : MeasurableSet E) (he : ∀ᵐ x ∂μ, x ∈ E) (hsub : E ⊆ U)
    (hl : ∀ x ∈ E, ∀ y ∈ E, L.l x = L.l y ↔ coarse x y)
    (hf : ∀ x ∈ E, ∀ y ∈ E, F.l x = F.l y ↔ fine x y)
    (hout : ∀ x y, F.l x = F.l y → x = y ∨ (x ∈ E ∧ y ∈ E))
    (back : ∀ x y, L.l (T x) = L.l (T y) → L.l x = L.l y) :
    WindowBound μ T L F m χ := by
  intro r hr
  obtain ⟨f, hfχ, hh⟩ := H
  obtain ⟨a, b, t, p, ha, haχ, hbχ, hbf, ht, hp, hft, hpr⟩ :=
    exists_pad_balance hχ hfχ hr
  obtain ⟨π, hm, hπ, hconst, hsep, hpair⟩ := hh a b ha haχ hbχ hbf
  have hb : b < p := lt_of_le_of_lt (le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr (haχ.trans hbχ).le) ht.le)) hp
  have ho : OnBlocks μ T L π a b f := by
    intro β hβ
    obtain ⟨K, C, hK, hμ, hc, h⟩ := hpair β hβ
    refine ⟨K ∩ E, C, hK.inter hE, ?_, hc, fun x hx y hy heq =>
      h x hx.1 (hsub hx.2) y hy.1 (hsub hy.2) ((hl _ hx.2 _ hy.2).mp heq)⟩
    have hnull : μ.real Eᶜ = 0 := by
      rw [measureReal_def, show μ Eᶜ = 0 from ae_iff.mp he, ENNReal.toReal_zero]
    rw [compl_inter]
    exact (measureReal_union_le _ _).trans_lt (by rwa [hnull, add_zero])
  let G : WindowChart μ T L F m p := {
    π := π
    measurable := hm
    bounded := hπ
    domain := E
    full := he
    separates := fun x hx y hy h h' => (hf x hx y hy).mpr
      (hsep x (hsub hx) y (hsub hy) ((hl x hx y hy).mp h) h')
    tracking := ho.tracking back ha (haχ.trans hbχ).le hbf ht hp hft }
  obtain ⟨K, hK, hpad⟩ := ho.padded ha (haχ.trans hbχ).le hbf ht hp hft hpr
  refine ⟨p, (hχ.trans hbχ).trans hb, by linarith only [hb, hpr], G, K, ?_, hK, hpad⟩
  intro x y h
  rcases hout x y h with rfl | ⟨hx, hy⟩
  · rfl
  exact hconst x (hsub hx) y (hsub hy) ((hf x hx y hy).mp h)

end LedrappierYoung
