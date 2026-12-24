import LedrappierYoung.ChartDecay

/-!
# Two-sided weights on a Lyapunov block

For the backward cocycle the signed growth rate c is minus the
corresponding forward Lyapunov exponent.
-/

namespace LedrappierYoung

/-- Exponential compensation with a penalty in both time directions. -/
noncomputable def lyapWeight (c δ : ℝ) (k : ℤ) : ℝ :=
  Real.exp (-c * (k:ℝ) - δ * |(k:ℝ)|)

@[simp] theorem lyapWeight_zero (c δ : ℝ) : lyapWeight c δ 0 = 1 := by
  simp [lyapWeight]

theorem lyapWeight_pos (c δ : ℝ) (k : ℤ) : 0 < lyapWeight c δ k := Real.exp_pos _

end LedrappierYoung
