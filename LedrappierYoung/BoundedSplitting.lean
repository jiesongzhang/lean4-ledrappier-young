import LedrappierYoung.RegularSplitting

/-!
# Regular splittings for bounded matrix cocycles

A common bound on the generator and its inverse controls both positive
logarithms by a constant on the probability space.
-/

open MeasureTheory ErgodicTheory
open scoped Matrix.Norms.L2Operator

namespace LedrappierYoung

variable {X : Type} [MeasurableSpace X] {d : ℕ} {μ : Measure X} {T : X ≃ᵐ X}

private theorem integrable_log_norm_of_bound [IsFiniteMeasure μ]
    {A : X → Matrix (Fin d) (Fin d) ℝ} (hm : Measurable A)
    {K : ℝ} (hb : ∀ x, ‖A x‖ ≤ K) : IntegrableLogNorm A μ := by
  have hl : Measurable Real.posLog := measurable_const.max Real.measurable_log
  have ha := hl.comp (measurable_l2_opNorm.comp hm)
  refine (integrable_const (Real.posLog K)).mono' ha.aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg Real.posLog_nonneg]
  exact Real.posLog_le_posLog ((neg_nonpos.mpr zero_le_one).trans (norm_nonneg _)) (hb x)

/-- Uniform operator bounds suffice for the simultaneous regular
splitting of all Oseledets bands. -/
theorem bounded_splitting [IsProbabilityMeasure μ] (ht : Ergodic T μ)
    (A : X → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ x, (A x).det ≠ 0) (hmeas : Measurable A)
    {K : ℝ} (hK : ∀ x, ‖A x‖ ≤ K ∧ ‖(A x)⁻¹‖ ≤ K) :
    ∃ k lam E rank U, RegularSplitting μ T A U k lam E rank :=
  regular_splitting ht A hA hmeas
    (integrable_log_norm_of_bound hmeas fun x => (hK x).1)
    (integrable_log_norm_of_bound (measurable_inv_matrix.comp hmeas) fun x => (hK x).2)

end LedrappierYoung
