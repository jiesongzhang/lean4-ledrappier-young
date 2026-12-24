import LedrappierYoung.BinaryCoordinate
import LedrappierYoung.RecurrentShift

/-!
# Recovering binary distances at a finite horizon

The two initial digits have uniformly separated images. Removing the common
prefix multiplies coordinate distances by at most the base at each step.
Choosing the base near two gives an arbitrarily small loss in the exponent.
-/

open InvariantGraphs.ShiftModel

namespace LedrappierYoung.Fast.ShiftExample

attribute [local instance] PiNat.metricSpace

private theorem digit_gap {g : (ℕ → Bool) → ℝ} (hi : Function.Injective g)
    (hl : ∀ x y, dist (g x) (g y) ≤ dist x y) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ∀ x y, x 0 ≠ y 0 → s ≤ dist (g x) (g y) := by
  have hc : Continuous g := (LipschitzWith.of_dist_le_mul (K := 1) (f := g) fun x y =>
    by simpa using hl x y).continuous
  let K := {z : (ℕ → Bool) × (ℕ → Bool) | z.1 0 ≠ z.2 0}
  have head : Continuous (fun x : ℕ → Bool => x 0) := continuous_apply 0
  have hK : IsCompact K :=
    ((isClosed_discrete {p : Bool × Bool | p.1 ≠ p.2}).preimage
      ((head.comp continuous_fst).prodMk (head.comp continuous_snd))).isCompact
  have hk : K.Nonempty := ⟨(fun _ => false, fun _ => true), Bool.false_ne_true⟩
  obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn hk
    ((hc.comp continuous_fst).dist (hc.comp continuous_snd)).continuousOn
  refine ⟨dist (g z.1) (g z.2), dist_pos.mpr (fun h => hz (congrFun (hi h) 0)),
    (hl _ _).trans (PiNat.dist_le_one _ _), fun x y h => ?_⟩
  exact hmin (show (x, y) ∈ K from h)

/-- Up to the dyadic resolution at time `n`, the inverse coordinate
has a Lipschitz bound of order `exp (n * ε)`. -/
theorem digit_bounds {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : (ℕ → Bool) → ℝ) (C : ℝ), 1 ≤ C ∧ Measurable g ∧ (∀ x, |g x| ≤ 1) ∧
      Function.Injective g ∧ (∀ x y, dist (g x) (g y) ≤ dist x y) ∧
      ∀ (x y : ℕ → Bool) (n : ℕ), dist x y ≤
        C * (scale ε n * dist (g x) (g y) + scale (-Real.log 2) n) := by
  have hex := Real.one_lt_exp_iff.mpr hε
  obtain ⟨b, hb, hb'⟩ := exists_between (show 2 < 2 * Real.exp ε by linarith)
  obtain ⟨g, hm, hbound, hi, hstep, hl⟩ := binary_coordinate_lipschitz hb
  obtain ⟨s, hs, hs₁, hgap⟩ := digit_gap hi hl
  have hsep (k : ℕ) (x y : ℕ → Bool) (h : ∀ i < k, x i = y i) (hne : x k ≠ y k) :
      s ≤ b ^ k * dist (g x) (g y) := by
    induction k generalizing x y with
    | zero => simpa using hgap x y hne
    | succ k ih =>
      have ht := ih (tail x) (tail y) (fun i hi => h (i+1) (Nat.succ_lt_succ hi)) hne
      rw [pow_succ, mul_assoc]
      exact ht.trans (mul_le_mul_of_nonneg_left (hstep x y (h 0 (Nat.zero_lt_succ k)))
        (pow_nonneg (by linarith only [hb]) _))
  refine ⟨g, s⁻¹, (one_le_inv₀ hs).mpr hs₁, hm, hbound, hi, hl, ?_⟩
  intro x y n
  rw [le_inv_mul_iff₀ hs]
  by_cases hn : ∀ i < n, x i = y i
  · apply le_add_of_nonneg_of_le (mul_nonneg (scale_pos _ _).le dist_nonneg)
    rw [scale, Real.exp_nat_mul, Real.exp_neg, Real.exp_log zero_lt_two, ← one_div]
    exact (mul_le_of_le_one_left dist_nonneg hs₁).trans
      (PiNat.mem_cylinder_iff_dist_le.mp (PiNat.mem_cylinder_iff.mpr hn))
  have hne : x ≠ y := fun h => hn fun i _ => congrFun h i
  let k := PiNat.firstDiff x y
  have hk : k < n := lt_of_not_ge fun h => hn fun i hi =>
    PiNat.apply_eq_of_lt_firstDiff (hi.trans_le h)
  apply le_add_of_le_of_nonneg _ (scale_pos _ _).le
  rw [PiNat.dist_eq_of_ne hne, mul_comm s, scale, Real.exp_nat_mul]
  calc
    _ ≤ (1 / 2 : ℝ) ^ k * (b ^ k * dist (g x) (g y)) :=
      mul_le_mul_of_nonneg_left
        (hsep k x y (PiNat.mem_cylinder_firstDiff x y) (PiNat.apply_firstDiff_ne hne))
        (by positivity)
    _ = (1 / 2 * b) ^ k * dist (g x) (g y) := by rw [mul_pow, mul_assoc]
    _ ≤ Real.exp ε ^ n * dist (g x) (g y) := by
      apply mul_le_mul_of_nonneg_right _ dist_nonneg
      exact (pow_le_pow_left₀ (by linarith only [hb]) (by linarith only [hb']) k).trans
        (pow_le_pow_right₀ hex.le hk.le)

end LedrappierYoung.Fast.ShiftExample
