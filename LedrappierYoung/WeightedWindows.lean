import LedrappierYoung.VariableWindow
import LedrappierYoung.TrackingDelay

/-!
# Weighted windows inside a fast relation

Weight a chord at time i by exp(b i), where b lies in the spectral gap.
The weighted chord tends to zero for points on the same b-fast leaf.
A window inequality forces its maximum into a uniformly bounded initial
interval, so the variable window estimate improves the exponent by a.
-/

open MeasureTheory Set Filter SmoothDynamics.FastLeaves SmoothDynamics.Subordinate
open scoped Topology

namespace LedrappierYoung

variable {X : Type} [MetricSpace X]

/-- At the midpoint of each sufficiently long window the weighted chord is
exponentially small compared to the larger endpoint chord. -/
def WeightedWindows (T : X ≃ X) (K : Set X) (r t a b : ℝ) (N : ℕ) : Prop :=
  ∀ z ∈ K, ∀ x y, ∀ l : ℕ, N ≤ l →
    (∀ i : ℕ, i ≤ 2*l → dist (T.symm^[i] z) (T.symm^[i] x) ≤ r * scale (-t) i) →
    (∀ i : ℕ, i ≤ 2*l → dist (T.symm^[i] z) (T.symm^[i] y) ≤ r * scale (-t) i) →
    scale b l * dist (T.symm^[l] x) (T.symm^[l] y) ≤ scale (-a) l *
      max (dist x y) (scale b (2*l) * dist (T.symm^[2*l] x) (T.symm^[2*l] y))

/-- Upgrade a pointwise fast relation to a uniform estimate. The time
when the weighted distance becomes small can depend on the pair. -/
theorem weighted_decay {d : ℕ → ℝ} {N : ℕ} {a b C : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < C) (hd : ∀ i, d i ≤ C)
    (ht : Tendsto (fun i => scale b i * d i) atTop (𝓝 0))
    (hw : ∀ i : ℕ, N ≤ i → ∃ k : ℕ, 0 < k ∧ k ≤ i ∧
      scale b i * d i ≤ scale (-a) k *
        max (scale b (i-k) * d (i-k)) (scale b (i+k) * d (i+k))) :
    ∀ i, d i ≤ (C * scale (b+a) N) * scale (-(b+a)) i := by
  let e := fun i => scale b i * d i
  have hp := mul_pos (scale_pos b N) hc
  obtain ⟨M, hM⟩ := eventually_atTop.mp (ht.eventually_lt_const hp)
  have bounded (i : ℕ) : e i ≤ scale b N * C := by
    obtain ⟨j, _, hm⟩ := (Finset.Iic M).exists_max_image e Finset.nonempty_Iic
    by_contra! h
    have hi : i ≤ M := le_of_not_gt fun h' => h.not_ge (hM i h'.le).le
    have big := h.trans_le (hm i (Finset.mem_Iic.mpr hi))
    have all' (l : ℕ) : e l ≤ e j := by
      rcases le_total l M with h₁ | h₁
      · exact hm l (Finset.mem_Iic.mpr h₁)
      · exact (hM l h₁).le.trans big.le
    have hj' : N ≤ j := by
      by_contra! hlt
      have hle : scale b j ≤ scale b N :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlt.le) hb.le)
      exact big.not_ge ((mul_le_mul_of_nonneg_left (hd j) (scale_pos b j).le).trans
        (mul_le_mul_of_nonneg_right hle hc.le))
    obtain ⟨k, hk, _, hstep⟩ := hw j hj'
    have hl : scale (-a) k < 1 :=
      Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg (by positivity) (neg_lt_zero.mpr ha))
    exact (mul_lt_of_lt_one_left (hp.trans big) hl).not_ge
      (hstep.trans (mul_le_mul_of_nonneg_left (max_le (all' _) (all' _)) (scale_pos _ _).le))
  intro i
  have h := variable_window_decay_endpoints (d := e) ha hp bounded hw i
  apply (mul_le_mul_iff_right₀ (scale_pos b i)).mp
  refine h.trans_eq ?_
  calc
    scale b N * C * scale a N * scale (-a) i =
        C * (scale b N * scale a N) * scale (-a) i := by ring
    _ = scale b i * (C * scale (b+a) N * scale (-(b+a)) i) := by
      have hN : scale b N * scale a N = scale (b+a) N := by
        rw [scale, scale, scale, ← Real.exp_add, mul_add]
      have hi : scale (-a) i = scale b i * scale (-(b+a)) i := by
        rw [scale, scale, scale, ← Real.exp_add, ← mul_add, show b + -(b+a) = -a by ring]
      rw [hN, hi]
      ring

namespace Recurrent

/-- Uniform backward decay is needed only within the terminal fast set. -/
def FastDecay {I : Type} [MeasurableSpace X] (μ : Measure X) (T : X ≃ X)
    (w : X → I) (b s : ℝ) : Prop :=
  ∃ (U : Set X) (C : X → ℝ), MeasurableSet U ∧ (∀ᵐ x ∂μ, x ∈ U) ∧
    Measurable C ∧ (∀ x, 1 ≤ C x) ∧ ∀ x ∈ U, ∀ y, past T w x = past T w y →
      y ∈ leaf T b x →
      ∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] y) ≤ C x * scale (-s) n

end Recurrent
end LedrappierYoung
