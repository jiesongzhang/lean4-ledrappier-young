import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.SpecialFunctions.Exp

open MeasureTheory
open scoped ENNReal

namespace LedrappierYoung

noncomputable def evol (a : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp a)

theorem evol_mul (a b : ℝ) : evol a * evol b = evol (a+b) := by
  rw [evol, evol, evol, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos a).le]

@[simp] theorem evol_zero : evol 0 = 1 := by simp [evol]

theorem evol_mono {a b : ℝ} (h : a ≤ b) : evol a ≤ evol b :=
  ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h)

theorem le_of_evol_mul_le {x y : ℝ≥0∞} {a : ℝ} (h : evol a * x ≤ y) :
    x ≤ evol (-a) * y := by
  simpa only [← mul_assoc, evol_mul, neg_add_cancel, evol_zero, one_mul] using
    mul_le_mul_of_nonneg_left h (show 0 ≤ evol (-a) from bot_le)

theorem evol_mul_le_of_le {x y : ℝ≥0∞} {a : ℝ} (h : x ≤ evol a * y) :
    evol (-a) * x ≤ y := by
  simpa only [← mul_assoc, evol_mul, neg_add_cancel, evol_zero, one_mul] using
    mul_le_mul_of_nonneg_left h (show 0 ≤ evol (-a) from bot_le)

end LedrappierYoung
