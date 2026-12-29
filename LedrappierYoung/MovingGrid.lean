import LedrappierYoung.GridCut
import Mathlib.Algebra.Order.Interval.Set.Group

/-!
# A common grid shift for a sequence of observables

The sequence can depend on the time index in an arbitrary measurable
way. On the product of the shift and point spaces the mass of each
boundary layer is twice its width. This gives a common shift by
Borel–Cantelli and Fubini.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace LedrappierYoung.Recurrent

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

private theorem moving_clearance {f : ℕ → X → ℝ} (hf : ∀ n, Measurable (f n))
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (hs : Summable r) :
    ∀ᵐ p ∂(volume : Measure ℝ).prod μ, ∃ δ : ℝ, 0 < δ ∧
      ∀ n, δ * r n ≤ |f n p.2 - p.1| := by
  let B (n : ℕ) (a : ℝ) := {p : ℝ × X | |f n p.2 - p.1| ≤ a}
  have hv (n : ℕ) (a : ℝ) : (volume : Measure ℝ).prod μ (B n a) = ENNReal.ofReal (2 * a) := by
    have hm : MeasurableSet (B n a) :=
      measurableSet_le (continuous_abs.measurable.comp
        (((hf n).comp measurable_snd).sub measurable_fst)) measurable_const
    calc
      _ = ∫⁻ _x : X, ENNReal.ofReal (2 * a) ∂μ := by
        rw [Measure.prod_apply_symm hm]
        refine lintegral_congr fun x => ?_
        have he : (fun t => (t, x)) ⁻¹' B n a = Icc (f n x - a) (f n x + a) := by
          ext t
          exact Set.mem_Icc_iff_abs_le (x := f n x) (y := t) (z := a)
        rw [he, Real.volume_Icc, add_sub_sub_cancel, two_mul]
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  have hpos : ∀ᵐ p ∂(volume : Measure ℝ).prod μ, ∀ n, 0 < |f n p.2 - p.1| := by
    refine ae_all_iff.mpr fun n => ?_
    have hz : (volume : Measure ℝ).prod μ (B n 0) = 0 := by simp [hv]
    exact (measure_eq_zero_iff_ae_notMem.mp hz).mono fun _ h => lt_of_not_ge h
  have hsum : (∑' n, (volume : Measure ℝ).prod μ (B n (r n))) ≠ ∞ := by
    simp_rw [hv]
    exact (hs.mul_left 2).tsum_ofReal_ne_top
  filter_upwards [hpos, ae_eventually_notMem hsum] with p hp htail
  obtain ⟨N, hN⟩ := htail.exists_forall_of_atTop
  obtain ⟨k, _, hk⟩ := (Finset.range (N + 1)).exists_min_image
    (fun n => |f n p.2 - p.1| / r n) (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
  refine ⟨min 1 (|f k p.2 - p.1| / r k), lt_min zero_lt_one (div_pos (hp k) (hr k)), ?_⟩
  intro n
  rcases le_total n N with hn | hn
  · exact (le_div_iff₀ (hr n)).mp ((min_le_right _ _).trans
      (hk n (Finset.mem_range_succ_iff.mpr hn)))
  · exact (mul_le_of_le_one_left (hr n).le (min_le_left _ _)).trans (lt_of_not_ge (hN n hn)).le

/-- A single shift works for any summable sequence of positive widths bounded by one. -/
theorem grid_cut_of_summable {m : ℕ} {g : ℕ → X → Fin m → ℝ} (hg : ∀ n, Measurable (g n))
    {w : ℕ → ℝ} (hw : ∀ n, 0 < w n) (hle : ∀ n, w n ≤ 1) (hs : Summable w) :
    ∃ t : ℝ, ∀ᵐ x ∂μ, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ j : Fin m, ∀ y : ℝ,
      |y - g n x j| < C * w n → ⌊g n x j - t⌋ = ⌊y - t⌋ := by
  have hgood : ∀ᵐ p ∂(volume : Measure ℝ).prod μ, ∀ j : Fin m, ∃ δ : ℝ, 0 < δ ∧
      ∀ n, δ * w n ≤ |Int.fract (g n p.2 j) - p.1| :=
    ae_all_iff.mpr fun j => moving_clearance (μ := μ) (f := fun n x => Int.fract (g n x j))
      (fun n => ((hg n).eval (a := j)).fract) hw hs
  have hvol : volume (Ioo (1/4 : ℝ) (3/4)) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  obtain ⟨t, ht, ht'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hvol
    (ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hgood))
  refine ⟨t, ?_⟩
  filter_upwards [ht'] with x hx
  choose δ hδ hbound using hx
  have hnear : ∀ᶠ c : ℝ in 𝓝 0, c < 1/4 ∧ ∀ j, c < δ j :=
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/4)).and
      (eventually_all.mpr fun j => eventually_lt_nhds (hδ j))
  have hpos : ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c := eventually_mem_nhdsWithin
  obtain ⟨C, hC, hcap, hCδ⟩ := (hpos.and (hnear.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨C, hC, fun n j y hy => floor_stable ht ?_ ?_⟩
  · exact (hy.trans_le (mul_le_of_le_one_right hC.le (hle n))).trans hcap
  · exact hy.trans_le ((mul_le_mul_of_nonneg_right (hCδ j).le (hw n).le).trans
      (hbound j n))

/-- A single shift works in every coordinate at every time, with a
positive perturbation constant depending only on the point. -/
theorem moving_grid_cut {m : ℕ} {g : ℕ → X → Fin m → ℝ} (hg : ∀ n, Measurable (g n))
    {r : ℝ} (hr : 0 < r) :
    ∃ t : ℝ, ∀ᵐ x ∂μ, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ j : Fin m, ∀ y : ℝ,
      |y - g n x j| < C * scale (-r) n → ⌊g n x j - t⌋ = ⌊y - t⌋ := by
  refine grid_cut_of_summable hg (scale_pos (-r)) (fun n => ?_) ?_
  · exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos
      (Nat.cast_nonneg n) (neg_nonpos.mpr hr.le))
  · unfold scale
    simpa only [Real.exp_nat_mul] using summable_geometric_of_lt_one
      (Real.exp_pos (-r)).le (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hr))

end LedrappierYoung.Recurrent
