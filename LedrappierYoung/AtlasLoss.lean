import LedrappierYoung.MovingChart

/-!
# Trading unused chart precision for a larger allowed loss
-/

open MeasureTheory

namespace LedrappierYoung.MovingChart

variable {X S W V : Type} [MetricSpace X] [MeasurableSpace X]
    [NormedAddCommGroup S] [NormedAddCommGroup W] [NormedAddCommGroup V]
    [NormedSpace ℝ W] [NormedSpace ℝ V]
    [MeasurableSpace S] [MeasurableSpace W] [MeasurableSpace V]
    {T : X ≃ X} {Z : Set X} {pairs : X → X → Prop}
    {G : MovingChart X S W V} {g η θ B : ℝ} {C : X → ℝ}

theorem Atlas.increase (H : G.Atlas T Z pairs g θ B C) (h : θ ≤ η) :
    G.Atlas T Z pairs g η B C := by
  have hl (n : ℕ) : scale θ n ≤ scale η n :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
  have hb := zero_le_one.trans H.size
  refine { H with read_bound := ?_, inverse_bound := ?_ }
  · intro x hx n a ha b he
    exact (H.read_bound x hx n a ha b he).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hl _) (hb.trans (H.distortion x))) dist_nonneg)
  · intro x hx n a ha b he
    exact (H.inverse_bound x hx n a ha b he).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hl _) hb) dist_nonneg)

end LedrappierYoung.MovingChart
