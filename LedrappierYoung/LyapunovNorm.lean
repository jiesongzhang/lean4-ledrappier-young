import LedrappierYoung.LyapunovGrowth
import LedrappierYoung.GramFrame
import LedrappierYoung.ChartDerivative

/-!
# Lyapunov norm under a one-step shift

The identity term dominates the original norm. Shifting the orbit by one
compensates for the signed rate up to the two-sided weight penalty.
-/

namespace LedrappierYoung

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c δ : ℝ} {P Q : ℤ → E →L[ℝ] E} {v w : E}

/-- The square root of the weighted orbit energy, used on blocks where
the defining series converges. -/
noncomputable def lyapNorm (c δ : ℝ) (P : ℤ → E →L[ℝ] E) (v : E) : ℝ :=
  Real.sqrt (∑' k : ℤ, ‖lyapWeight c δ k • P k v‖ ^ 2)

/-- The time-zero summand gives a lower bound without any distortion. -/
theorem le_lyapNorm (h0 : P 0 = ContinuousLinearMap.id ℝ E)
    (hp : Summable fun k : ℤ => ‖lyapWeight c δ k • P k v‖ ^ 2) :
    ‖v‖ ≤ lyapNorm c δ P v := by
  apply Real.le_sqrt_of_sq_le
  simpa only [lyapWeight_zero, one_smul, h0, ContinuousLinearMap.id_apply] using
    hp.le_tsum 0 (fun _ _ => sq_nonneg _)

private theorem weight_step (c : ℝ) (hd : 0 < δ) (k : ℤ) :
    Real.exp (c - δ) * lyapWeight c δ (k + 1) ≤ lyapWeight c δ k ∧
    lyapWeight c δ k ≤ Real.exp (c + δ) * lyapWeight c δ (k + 1) := by
  have h₁ : |(k : ℝ)| ≤ |(k : ℝ) + 1| + 1 := by
    simpa only [add_sub_cancel_right, abs_one] using abs_sub ((k : ℝ) + 1) 1
  have h₂ : |(k : ℝ) + 1| ≤ |(k : ℝ)| + 1 := by
    simpa only [abs_one] using abs_add_le (k : ℝ) 1
  simp only [lyapWeight, Int.cast_add, Int.cast_one, ← Real.exp_add, Real.exp_le_exp]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h₁ hd.le]
  · linarith only [mul_le_mul_of_nonneg_left h₂ hd.le]

/-- The shifted norm realizes the signed exponential rate to tolerance δ. -/
theorem lyapNorm_shift (hd : 0 < δ)
    (hp : Summable fun k : ℤ => ‖lyapWeight c δ k • P k v‖ ^ 2)
    (hq : Summable fun k : ℤ => ‖lyapWeight c δ k • Q k w‖ ^ 2)
    (h : ∀ k : ℤ, Q k w = P (k + 1) v) :
    Real.exp (c - δ) * lyapNorm c δ P v ≤ lyapNorm c δ Q w ∧
    lyapNorm c δ Q w ≤ Real.exp (c + δ) * lyapNorm c δ P v := by
  let f := fun k : ℤ => ‖lyapWeight c δ k • P k v‖ ^ 2
  let g := fun k : ℤ => ‖lyapWeight c δ k • Q k w‖ ^ 2
  have hf : Summable (fun k => f (k + 1)) :=
    hp.comp_injective (Equiv.addRight (1 : ℤ)).injective
  have hsum : (∑' k : ℤ, f (k + 1)) = ∑' k : ℤ, f k :=
    (Equiv.addRight (1 : ℤ)).tsum_eq f
  have step (k : ℤ) : Real.exp (c - δ) ^ 2 * f (k + 1) ≤ g k ∧
      g k ≤ Real.exp (c + δ) ^ 2 * f (k + 1) := by
    obtain ⟨hl, hu⟩ := weight_step c hd k
    simp only [f, g, h k, norm_smul, Real.norm_of_nonneg (lyapWeight_pos _ _ _).le,
      ← mul_pow, ← mul_assoc]
    constructor
    · exact pow_le_pow_left₀
        (mul_nonneg (mul_nonneg (Real.exp_pos _).le (lyapWeight_pos _ _ _).le) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hl (norm_nonneg _)) 2
    · exact pow_le_pow_left₀ (mul_nonneg (lyapWeight_pos _ _ _).le (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hu (norm_nonneg _)) 2
  have hl := Real.sqrt_le_sqrt
    ((hf.mul_left (Real.exp (c - δ) ^ 2)).tsum_le_tsum (fun k => (step k).1) hq)
  have hu := Real.sqrt_le_sqrt
    (hq.tsum_le_tsum (fun k => (step k).2) (hf.mul_left (Real.exp (c + δ) ^ 2)))
  rw [tsum_mul_left, hsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le] at hl hu
  exact ⟨hl, hu⟩

end LedrappierYoung
