module

public import SmoothDynamics.BoundaryClearance
import Mathlib.Tactic.Linarith

/-!
# One finite observation with two time directions

Choose a common ball radius by intersecting two full-measure sets of cuts.
The same finite alphabet then works for both sequences of boundary widths.
-/

@[expose] public section

open MeasureTheory Filter SmoothDynamics.BoundaryClearance
open scoped ENNReal

namespace InvariantGraphs.SingleRate

private theorem same_side {a b t : ℝ} (h : |a - b| < |a - t|) : a < t ↔ b < t := by
  constructor
  · intro ha
    rw [abs_of_neg (sub_neg.mpr ha)] at h
    linarith [(abs_lt.mp h).1]
  · intro hb
    by_contra! ha
    rw [abs_of_nonneg (sub_nonneg.mpr ha)] at h
    linarith [(abs_lt.mp h).2]

/-- Along a typical orbit the same label is locally constant with forward
radii proportional to `w n` and backward radii proportional to `ρ ^ n`. -/
theorem both_times {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] {T : X ≃ X} {μ : Measure X} [IsFiniteMeasure μ]
    {ε ρ : ℝ} {w : ℕ → ℝ} (hT : MeasurePreserving T μ μ)
    (hi : MeasurePreserving T.symm μ μ) (hε : 0 < ε) (hρ : 0 < ρ) (hlt : ρ < 1)
    (hw : ∀ n, 0 < w n) (hs : Summable w) :
    ∃ k : ℕ, ∃ a : X → Fin k → Bool, Measurable a ∧
      (∀ x y, a x = a y → dist x y < ε) ∧
      ∀ᵐ x ∂μ, (∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) (y : X),
        dist (T^[n] x) y < δ * w n → a (T^[n] x) = a y) ∧
        (∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) (y : X),
        dist (T.symm^[n] x) y < δ * ρ ^ n → a (T.symm^[n] x) = a y) := by
  classical
  obtain ⟨s, _, hfin, hcover⟩ := finite_cover_balls_of_compact
    (X := X) isCompact_univ (show 0 < ε / 4 by linarith)
  let := hfin.fintype
  let k := Fintype.card s
  let e : s ≃ Fin k := Fintype.equivFin s
  let z (i : Fin k) : X := e.symm i
  have hnet (x : X) : ∃ i, dist x (z i) < ε / 4 := by
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hcover (Set.mem_univ x))
    refine ⟨e ⟨y, hy⟩, ?_⟩
    simpa only [z, Equiv.symm_apply_apply] using Metric.mem_ball.mp hxy
  let Good (r : ℕ → ℝ) (t : ℝ) := ∀ i, (∑' n, μ {x | |dist x (z i) - t| ≤ r n}) ≠ ∞
  have hfull {r : ℕ → ℝ} (hr : Summable r) : ∀ᵐ t : ℝ ∂volume, Good r t :=
    ae_all_iff.mpr fun i => ae_summable_layers μ
      (continuous_id.dist (continuous_const (y := z i))).measurable hr
  have hvol : volume (Set.Ioo (ε / 4) (ε / 2)) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  obtain ⟨t, ht, hf, hb⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hvol
    (ae_restrict_of_ae ((hfull hs).and (hfull (summable_geometric_of_lt_one hρ.le hlt))))
  let a (x : X) (i : Fin k) := decide (dist x (z i) < t)
  have stable {F : X → X} (hF : MeasurePreserving F μ μ) {r : ℕ → ℝ}
      (hr : ∀ n, 0 < r n) (hgood : Good r t) :
      ∀ᵐ x ∂μ, ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) (y : X),
        dist (F^[n] x) y < δ * r n → a (F^[n] x) = a y := by
    have hc : ∀ᵐ x ∂μ, ∀ i, ∃ δ : ℝ, 0 < δ ∧
        ∀ n, δ * r n ≤ |dist (F^[n] x) (z i) - t| := ae_all_iff.mpr fun i =>
      ae_clearance_of_summable (b := fun y => |dist y (z i) - t|) hF hr (hgood i)
    filter_upwards [hc] with x hx
    choose δ hδ hbound using hx
    obtain ⟨j, _⟩ := hnet x
    obtain ⟨l, _, hl⟩ := Finset.univ.exists_min_image δ ⟨j, Finset.mem_univ _⟩
    refine ⟨δ l, hδ l, fun n y hy => funext fun i => ?_⟩
    have hlt := (abs_dist_sub_le (F^[n] x) y (z i)).trans_lt
      (hy.trans_le ((mul_le_mul_of_nonneg_right (hl i (Finset.mem_univ _)) (hr n).le).trans
        (hbound i n)))
    simp only [a, same_side hlt]

  refine ⟨k, a, measurable_pi_iff.mpr fun i => measurable_to_bool ?_, ?_,
    (stable hT hw hf).and (stable hi (r := fun n => ρ ^ n) (pow_pos hρ) hb)⟩
  · simpa only [a, Set.preimage, Set.mem_singleton_iff, decide_eq_true_eq, id_eq] using
      (isOpen_lt (continuous_id.dist (continuous_const (y := z i)))
        (continuous_const (y := t))).measurableSet
  · intro x y hxy
    obtain ⟨i, hi⟩ := hnet x
    have hx : a x i = true := decide_eq_true (hi.trans ht.1)
    rw [hxy] at hx
    have hy : dist y (z i) < t := of_decide_eq_true hx
    exact (dist_triangle_right x y (z i)).trans_lt (by linarith [ht.2])

end InvariantGraphs.SingleRate
