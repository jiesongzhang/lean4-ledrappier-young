import LedrappierYoung.LeafClearance
import SlowSequence

/-!
# One observation for all positive backward rates

The summable subexponential boundary widths are used in backward time.
Every exponentially decreasing sequence is bounded by a constant times
these widths. Only the constant depends on the choice of exponent.
-/

open Filter MeasureTheory Set InvariantGraphs InvariantGraphs.RateBridge
open SmoothDynamics.Subordinate

namespace LedrappierYoung.Recurrent

variable {X : Type} [MetricSpace X] [MeasurableSpace X] {μ : Measure X} {T : X ≃ X}

/-- A single finite observation and a single conull set suffice even
when the backward rate is chosen after the centre is fixed. -/
theorem exists_clear_all [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure μ]
    {ε : ℝ} (hε : 0 < ε) (ht : MeasurePreserving T μ μ) (hi : MeasurePreserving T.symm μ μ) :
    ∃ k : ℕ, ∃ a : X → Fin k → Bool, Measurable a ∧
      (∀ x y, a x = a y → dist x y < ε) ∧
      ∀ᵐ x ∂μ, ∀ b : ℝ, 0 < b → ∃ δ : ℝ, 0 < δ ∧ ∀ y,
        (∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] y) ≤ δ * scale (-b) n) →
        past T a x = past T a y := by
  obtain ⟨w, hw, _, hs, hr⟩ := SingleRate.exists_slow
  obtain ⟨k, a, ha, hf, hc⟩ := SingleRate.both_times (T := T.symm) (ρ := 1 / 2)
    hi ht hε (by norm_num) (by norm_num) hw hs
  refine ⟨k, a, ha, hf, ?_⟩
  filter_upwards [hc] with x hx
  obtain ⟨η, hη, h⟩ := hx.1
  intro b hb
  have hbounded : BddAbove (range fun n => scale (-b) n / w n) := by
    apply IsBoundedUnder.bddAbove_range
    refine ⟨1, eventually_map.mpr ?_⟩
    filter_upwards [rate_le_scale (rate_div (scale_rate (-b)) hr)
      (show -b - 0 < 0 by simpa)] with n hn
    simpa [scale] using hn
  obtain ⟨C, hC⟩ := hbounded
  have hpos : 0 < C := (div_pos (scale_pos _ _) (hw 0)).trans_le (hC (mem_range_self 0))
  refine ⟨η / (C + 1), by positivity, fun y hy => ?_⟩
  funext n
  apply h n
  refine (hy n).trans_lt ?_
  have hlt : scale (-b) n < (C + 1) * w n :=
    (div_lt_iff₀ (hw n)).mp ((hC (mem_range_self n)).trans_lt (by linarith))
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < C + 1), mul_assoc, mul_comm (w n)]
  exact mul_lt_mul_of_pos_left hlt hη

end LedrappierYoung.Recurrent
