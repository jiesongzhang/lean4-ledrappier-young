import LedrappierYoung.LyapunovGrowth
import LedrappierYoung.FrameSelection

/-!
# A band of two-sided growth rates

Time k here counts steps of the backward map. The fast and slow blocks
may contain many exponents. A vector in a sum of exponent spaces can
have different extremal rates in the two directions.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace LedrappierYoung

variable {X E : Type} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    {T : X ≃ X} {U : Set X} {A F : X → E ≃L[ℝ] E} {c σ δ K : ℝ}

/-- The log rates are measured in the original norm. The time-one
operator A x acts from x to the predecessor of x. -/
structure BlockGrowth (T : X ≃ X) (U : Set X) (A : X → E ≃L[ℝ] E) (c σ K : ℝ) where
  P : X → ℤ → E →L[ℝ] E
  width : 0 ≤ σ
  size : 1 ≤ K
  bound : ∀ x ∈ U, ‖(A x).toContinuousLinearMap‖ ≤ K
  inverse : ∀ x ∈ U, ‖(A x).symm.toContinuousLinearMap‖ ≤ K
  measurable : ∀ k v, Measurable fun x => ‖P x k v‖
  zero : ∀ x ∈ U, P x 0 = ContinuousLinearMap.id ℝ E
  shift : ∀ x ∈ U, ∀ k v, P (T.symm x) k (A x v) = P x (k+1) v
  rates : ∀ x ∈ U, ∀ v ≠ 0, ∃ a b : ℝ, a ≤ c + σ ∧ b ≤ -c + σ ∧
    Tendsto (fun n : ℕ => Real.log ‖P x n v‖ / (n:ℝ)) atTop (𝓝 a) ∧
    Tendsto (fun n : ℕ => Real.log ‖P x (-(n:ℤ)) v‖ / (n:ℝ)) atTop (𝓝 b)

theorem BlockGrowth.summable (G : BlockGrowth T U A c σ K) (hd : σ < δ)
    {x : X} (hx : x ∈ U) (v : E) :
    Summable (fun k : ℤ => ‖lyapWeight c δ k • G.P x k v‖ ^ 2) := by
  by_cases hv : v = 0
  · simp [hv]
  obtain ⟨a, b, ha, hb, hf, hr⟩ := G.rates x hx v hv
  apply Summable.of_nat_of_neg
  · refine (summable_lyap_half (δ := c + δ - a) (by linarith)
      (fun n => G.P x n v) hf).congr fun n => ?_
    rw [lyapWeight, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    ring_nf
  · refine (summable_lyap_half (δ := -c + δ - b) (by linarith)
      (fun n => G.P x (-(n:ℤ)) v) hr).congr fun n => ?_
    rw [lyapWeight, Int.cast_neg, Int.cast_natCast, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    ring_nf

/-- The adapted matrices between consecutive frames. -/
noncomputable def adaptedStep (T : X ≃ X) (A F : X → E ≃L[ℝ] E) (x : X) :=
  (F x).symm.trans ((A x).trans (F (T.symm x)))

structure BlockFrame (T : X ≃ X) (U : Set X) (A F : X → E ≃L[ℝ] E) (c δ : ℝ) : Prop where
  indexed : IndexedFrame F
  inverse : ∀ x ∈ U, ‖(F x).symm.toContinuousLinearMap‖ ≤ 1
  step : ∀ x ∈ U, ∀ v, Real.exp (c-δ) * ‖F x v‖ ≤ ‖F (T.symm x) (A x v)‖ ∧
    ‖F (T.symm x) (A x v)‖ ≤ Real.exp (c+δ) * ‖F x v‖

namespace BlockFrame

variable (H : BlockFrame T U A F c δ) {x : X}
include H

theorem upper (hx : x ∈ U) :
    ‖(adaptedStep T A F x).toContinuousLinearMap‖ ≤ Real.exp (c+δ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun v => ?_
  have h := (H.step x hx ((F x).symm v)).2
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  exact h

theorem lower (hx : x ∈ U) (v : E) :
    Real.exp (c-δ) * ‖v‖ ≤ ‖adaptedStep T A F x v‖ := by
  have h := (H.step x hx ((F x).symm v)).1
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  exact h

end BlockFrame
end LedrappierYoung
