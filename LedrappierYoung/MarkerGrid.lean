import LedrappierYoung.MarkerTube
import LedrappierYoung.MarkerCost
import LedrappierYoung.AdaptiveClearance

/-!
# Exponential resolution across gaps between backward markers

A fixed offset in the grid level enforces the initial mesh. A fixed
integer multiple of the past marker cost gives arbitrarily fast mesh
decay with the time since a visit, while retaining bounded branching.
-/

open Filter MeasureTheory Set
open scoped NNReal

namespace LedrappierYoung.Recurrent

variable {X : Type} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ X} {m : ℕ} {π : X → Fin m → ℝ} {P J L : ℝ≥0}

/-- Stable marker membership controls the entire sequence of grid
levels. Only the digit boundaries need a random translation. -/
theorem marker_grid [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure μ]
    (hi : Ergodic T.symm μ) (hT : LipschitzWith L T) (hπ : LipschitzWith P π)
    (hj : AntilipschitzWith J π) {G : Set X} (hm : MeasurableSet G) (hg : 0 < μ G)
    {b : ℝ} (hb : 0 < b) (hclear : ∀ᵐ x ∂μ, ∃ δ : ℝ, 0 < δ ∧ ∀ y,
      (∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] y) ≤ δ * scale (-b) n) →
      ∀ n : ℕ, T.symm^[n] x ∈ G ↔ T.symm^[n] y ∈ G)
    {ε D : ℝ} (he : 0 < ε) (hd : 0 < D) :
    ∃ w : X → ℕ × (Fin m → ℤ), Measurable w ∧ BoundedBranches T w ∧
      ClearPast μ T w univ b ∧ (∀ᵐ x ∂μ, ∀ n : ℕ, (∀ i : ℕ, i < n → T.symm^[i] x ∉ G) →
        ∀ y, w x = w y → dist x y ≤ ε * scale (-D) n) := by
  obtain ⟨k, hk, hjump, heq, hwait⟩ := marker_cost hi hm hg
  obtain ⟨B, hB⟩ := pow_unbounded_of_one_lt ((J : ℝ) / ε) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨d, hpow⟩ := pow_unbounded_of_one_lt (Real.exp D) (by norm_num : (1 : ℝ) < 2)
  let l (x : X) := B + d * k x
  have hl : Measurable l := (measurable_of_countable (fun n : ℕ => B + d * n)).comp hk
  have jump {i j : ℕ} (h : i ≤ j + 1) : B + d * i ≤ B + d * j + d := by
    simpa only [Nat.mul_add, Nat.mul_one, Nat.add_assoc] using
      Nat.add_le_add_left (Nat.mul_le_mul_left d h) B
  have hstep (x : X) : l x ≤ l (T x) + d ∧ l (T x) ≤ l x + d :=
    ⟨jump (hjump x).2, jump (hjump x).1⟩
  have hc : ClearPast μ T l univ b := by
    filter_upwards [hclear] with x hx
    obtain ⟨δ, hδ, h⟩ := hx
    refine ⟨δ, hδ, fun y _ _ hy => ?_⟩
    funext n
    change B + d * k (T.symm^[n] x) = B + d * k (T.symm^[n] y)
    rw [heq (T.symm^[n] x) (T.symm^[n] y) fun i => by
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
      exact h y hy _]
  obtain ⟨w, hw, hbr, hsmall, hwc⟩ := exists_adaptive hi hb hl hstep hc hT hπ hj
  refine ⟨w, hw, hbr, hwc, ?_⟩
  filter_upwards [hwait] with x hx n hn y hy
  refine (hsmall x y hy).trans ?_
  have hbase : (J : ℝ) / (2 : ℝ) ^ B ≤ ε :=
    (div_le_iff₀' (by positivity)).mpr ((div_le_iff₀ he).mp hB.le)
  unfold l
  rw [pow_add, pow_mul, ← div_div, scale, mul_neg, Real.exp_neg, ← div_eq_mul_inv,
    Real.exp_nat_mul]
  exact div_le_div₀ he.le hbase (pow_pos (Real.exp_pos _) _)
    ((pow_le_pow_right₀ (Real.one_le_exp_iff.mpr hd.le) (hx n hn)).trans
      (pow_le_pow_left₀ (Real.exp_pos _).le hpow.le _))

end LedrappierYoung.Recurrent
