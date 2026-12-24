import LedrappierYoung.BlockGrowth
import LedrappierYoung.FrameCost
import LedrappierYoung.LyapunovNorm

/-!
# From two-sided vector growth to measurable Lyapunov frames

The penalty in the norm uses only half the gap between the true
spectral band and the requested band. The rest pays for measurable
selection. There is no condition on the rate of convergence of the
individual Lyapunov limits.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace LedrappierYoung

variable {X E : Type} [MeasurableSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {T : X ≃ X} {U : Set X} {A F : X → E ≃L[ℝ] E} {c σ δ K : ℝ}

namespace BlockGrowth

variable (G : BlockGrowth T U A c σ K)

/-- Exact coordinates, with no measurability claim about this choice. -/
theorem exact_frame (hd : σ < δ) {x : X} (hx : x ∈ U) :
    ∃ L : E ≃L[ℝ] E, ∀ v, lyapNorm c δ (G.P x) v = ‖L v‖ := by
  let D (k : ℤ) := lyapWeight c δ k • G.P x k
  have h0 : D 0 = ContinuousLinearMap.id ℝ E := by simp [D, G.zero x hx]
  obtain ⟨L, hL⟩ := exists_gram_frame D h0 (G.summable hd hx)
  refine ⟨L, fun v => ?_⟩
  rw [← Real.sqrt_sq (norm_nonneg (L v)), hL]
  rfl

omit [FiniteDimensional ℝ E] in
theorem measurable_norm (v : E) :
    Measurable fun x => lyapNorm c δ (G.P x) v := by
  unfold lyapNorm
  refine Measurable.sqrt (Measurable.tsum fun k => ?_)
  simp only [norm_smul]
  exact (measurable_const.mul (G.measurable k v)).pow_const 2

include G

/-- The selected frames have nonexpanding inverses. Their conjugated
one-step maps have all rates between c - δ and c + δ. -/
theorem frames (hU : MeasurableSet U) (hi : ∀ x ∈ U, T.symm x ∈ U) (hd : σ < δ) :
    ∃ F : X → E ≃L[ℝ] E, BlockFrame T U A F c δ := by
  let d := (δ+σ)/2
  have hd' : σ < d := by unfold d; linarith
  have he : 0 < δ-d := by unfold d; linarith
  have hN (x) (hx : x ∈ U) (v) := le_lyapNorm (G.zero x hx) (G.summable hd' hx v)
  obtain ⟨F, hm, hF⟩ := select_frames hU (Real.one_lt_exp_iff.mpr he)
    (fun x => lyapNorm c d (G.P x)) G.measurable_norm hN (fun _ => G.exact_frame hd')
  refine ⟨F, hm, ?_, ?_⟩
  · intro x hx
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    have h := (hN x hx ((F x).symm v)).trans (hF x hx _).1
    rw [ContinuousLinearEquiv.apply_symm_apply] at h
    rw [one_mul]
    exact h
  intro x hx v
  have hy := hi x hx
  obtain ⟨hl, hu⟩ := lyapNorm_shift (G.width.trans_lt hd') (G.summable hd' hx v)
    (G.summable hd' hy (A x v)) (fun k => G.shift x hx k v)
  constructor
  · refine (mul_le_mul_of_nonneg_left (hF x hx v).2 (Real.exp_pos _).le).trans ?_
    rw [← mul_assoc, ← Real.exp_add, show c-δ+(δ-d) = c-d by ring]
    exact hl.trans (hF _ hy _).1
  · refine (hF _ hy _).2.trans ((mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le).trans ?_)
    rw [← mul_assoc, ← Real.exp_add, show δ-d+(c+d) = c+δ by ring]
    exact mul_le_mul_of_nonneg_left (hF _ hx _).1 (Real.exp_pos _).le

end BlockGrowth
end LedrappierYoung
