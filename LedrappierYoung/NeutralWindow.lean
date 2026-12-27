import LedrappierYoung.BackwardWindow
import LedrappierYoung.WindowChart

/-!
# Transverse tracking at a zero exponent

Choose a narrow band around zero, then compare the sections at times
zero and `j ≤ n` through the same ambient chord at time `-n`. The initial
precision absorbs the slow expansion, and the fast error still decays.
-/

open MeasureTheory Filter Set InvariantGraphs
open scoped Topology

namespace LedrappierYoung

variable {X : Type} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ X} {L F : Label X} {m : ℕ}

/-- The chart can vary with the width of the neutral band. Only separation
within coarse fibres is needed, and the fast error rate is fixed. -/
def NeutralCharts (μ : Measure X) (T : X ≃ X) (L F : Label X) (m : ℕ) : Prop :=
  ∃ f > (0 : ℝ), ∀ ε > (0 : ℝ), ε < f →
    ∃ (π : X → Fin m → ℝ) (U : Set X), Measurable π ∧ (∀ x, ‖π x‖ ≤ 1) ∧
      (∀ᵐ x ∂μ, x ∈ U) ∧
      (∀ x ∈ U, ∀ y ∈ U, L.l x = L.l y → π x = π y → F.l x = F.l y) ∧
      ∀ β > (0 : ℝ), ∃ (V : Set X) (C : ℝ), MeasurableSet V ∧ μ.real Vᶜ < β ∧
        1 ≤ C ∧ ∀ x ∈ V, ∀ y ∈ V, L.l x = L.l y →
          BackwardControl T x y (dist (π x) (π y)) (-ε) ε f C

private theorem neutral_balance {ε p f A d : ℝ} (hε : 0 < ε)
    (hp : 3 * ε < p) (hf : 2 * ε < f) (hA : 0 ≤ A) (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, ∀ j ≤ n,
      A * scale ε (j+n) * (scale (- -ε) n * scale (-p) n + scale (-f) n) < d := by
  have decay {u : ℝ} (hu : u < 0) : Tendsto (scale u) atTop (𝓝 0) := by
    unfold scale
    simpa only [Real.exp_nat_mul] using tendsto_pow_atTop_nhds_zero_of_lt_one
      (Real.exp_pos u).le (Real.exp_lt_one_iff.mpr hu)
  have h := ((decay (sub_neg.mpr hp)).add (decay (sub_neg.mpr hf))).const_mul A
  rw [add_zero, mul_zero] at h
  filter_upwards [h.eventually_lt_const hd] with n hn j hj
  have hjε := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hε.le
  refine lt_of_le_of_lt ?_ hn
  rw [mul_assoc A, mul_add]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hA <;>
    simp only [scale, Nat.cast_add, ← Real.exp_add, Real.exp_le_exp] <;>
    linarith only [hjε]

/-- A single narrow band suffices at a prescribed coding slope. In particular
the coarse label can be chosen after the slope is fixed. -/
theorem window_of_neutral_band {p ε f : ℝ}
    (hback : ∀ x y, L.l (T x) = L.l (T y) → L.l x = L.l y)
    (hε : 0 < ε) (hp : 3 * ε < p) (he : 2 * ε < f)
    {π : X → Fin m → ℝ} {U : Set X} (hm : Measurable π) (hb : ∀ x, ‖π x‖ ≤ 1)
    (hu : ∀ᵐ x ∂μ, x ∈ U)
    (hs : ∀ x ∈ U, ∀ y ∈ U, L.l x = L.l y → π x = π y → F.l x = F.l y)
    (hV : ∀ β > (0 : ℝ), ∃ (V : Set X) (C : ℝ), MeasurableSet V ∧ μ.real Vᶜ < β ∧
      1 ≤ C ∧ ∀ x ∈ V, ∀ y ∈ V, L.l x = L.l y →
        BackwardControl T x y (dist (π x) (π y)) (-ε) ε f C) :
    Nonempty (WindowChart μ T L F m p) := by
  have hf : 0 < f := (by positivity : 0 < 2 * ε).trans he
  refine ⟨π, hm, hb, U, hu, hs, ?_⟩
  intro d hd β hβ
  obtain ⟨V, C, hmv, hv, hc, hpair⟩ := hV β hβ
  have hc' : 0 < C := zero_lt_one.trans_le hc
  refine ⟨V, hmv, hv, ?_⟩
  filter_upwards [neutral_balance hε hp he (show 0 ≤ C * (C+1) by positivity) hd]
    with n hn x hx y hy hπ j hj hx' hy' hl
  have hl' : L.l x = L.l y := by
    clear hx' hy' hj
    induction j with
    | zero => exact hl
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at hl
      exact ih (hback _ _ hl)
  exact ((hpair x hx y hy hl').transport hc hf n (hpair _ hx' _ hy' hl) hπ).trans_lt
    (hn j hj.le)

/-- Any positive slope gives arbitrarily accurate tracking on large sets. -/
theorem NeutralCharts.window (H : NeutralCharts μ T L F m)
    (hback : ∀ x y, L.l (T x) = L.l (T y) → L.l x = L.l y)
    {p : ℝ} (hp : 0 < p) : Nonempty (WindowChart μ T L F m p) := by
  obtain ⟨f, hf, h⟩ := H
  obtain ⟨ε, hε, he⟩ := exists_between (lt_min (show 0 < p / 3 by positivity)
    (show 0 < f / 2 by positivity))
  obtain ⟨he₁, he₂⟩ := lt_min_iff.mp he
  obtain ⟨π, U, hm, hb, hu, hs, hV⟩ := h ε hε (he₂.trans (half_lt_self hf))
  exact window_of_neutral_band hback hε (by linarith only [he₁]) (by linarith only [he₂])
    hm hb hu hs hV

end LedrappierYoung
