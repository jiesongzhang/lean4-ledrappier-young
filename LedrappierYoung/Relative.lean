import LedrappierYoung.Insertion

/-!
# Changing the conditioning of a mixed block

Suppose that a finer label determines the block S and improves the rate
of the full block P by exactly the information in S. For every intermediate
block D, the same improvement follows by comparing likelihoods for D and
for the remaining information in P given D.
-/

open MeasureTheory ProbabilityTheory Filter SmoothDynamics.GrowthTransport

namespace LedrappierYoung.Block

variable {X Y Z : Type} [mX : MeasurableSpace X] [StandardBorelSpace X]
    [mY : MeasurableSpace Y] [StandardBorelSpace Y]
    [mZ : MeasurableSpace Z] [StandardBorelSpace Z]
    {μ : Measure X} [IsProbabilityMeasure μ]

/-- The change in logarithmic mass rate passes from the full observation
to all intermediate observations that retain the revealed block. -/
theorem relative_rate {a : X → Y} {b : X → Z} {S D P : ℕ → Block X} {s d p : ℝ}
    (ha : Measurable a) (hb : Measurable b)
    (hsb : ∀ n, (S n).info a ≤ MeasurableSpace.comap b inferInstance)
    (hsd : ∀ n, (S n).Coarser (D n)) (hdp : ∀ n, (D n).Coarser (P n))
    (hs : ∀ᵐ x ∂μ, HasRate (fun n => (S n).mass a μ x) s)
    (hd : ∀ᵐ x ∂μ, HasRate (fun n => (D n).mass a μ x) d)
    (hp : ∀ᵐ x ∂μ, HasRate (fun n => (P n).mass a μ x) p)
    (hr : ∀ᵐ x ∂μ, HasRate (fun n => (P n).mass b μ x) (p - s)) :
    ∀ᵐ x ∂μ, HasRate (fun n => (D n).mass b μ x) (d - s) := by
  have hab : mY.comap a ≤ mZ.comap b := by
    have h := hsb 0
    rw [info_eq] at h
    exact le_sup_left.trans h
  have h₁ := ae_likelihood (μ := μ) (I := fun n => (D n).I) (p := fun n => (D n).read)
    (fun n i => (D n).meas (measurableSet_singleton i))
    (A := fun n => (S n).info a) (B := fun _ => mZ.comap b) hsb (fun _ => hb.comap_le)
  have h₂ := ae_likelihood (μ := μ) (I := fun n => (P n).I) (p := fun n => (P n).read)
    (fun n i => (P n).meas (measurableSet_singleton i))
    (A := fun n => (D n).info a) (B := fun n => (D n).info b)
    (fun n => by rw [info_eq, info_eq]; exact sup_le_sup hab le_rfl)
    (fun n => (together_meas b hb _).comap_le)
  filter_upwards [hs, hd, hp, hr, h₁, h₂,
    ae_all_iff.mpr fun n => chain (μ := μ) ha (S n) (D n),
    ae_all_iff.mpr fun n => chain (μ := μ) ha (D n) (P n),
    ae_all_iff.mpr fun n => chain (μ := μ) hb (D n) (P n)]
      with x hs' hd' hp' hr' h₁' h₂' hsd' ha' hb'
  have hconst := hasRate_const (zero_lt_one : (0 : ℝ) < 1)
  rw [← add_zero (p - s)] at hr'
  rw [← add_zero (d - s)]
  refine rate_sandwich (v := fun n => (P n).mass b μ x) hp' hd' hs' hconst hconst hr' ?_ ?_ ?_
  · filter_upwards [h₁'] with n hn
    rw [mul_one, ← mass_of_coarser (hsd n), hsd' n, mul_comm, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hn (mass_nonneg (μ := μ) a (S n) x)
  · filter_upwards [h₂'] with n hn
    rw [← mass_of_coarser (a := a) (hdp n), ← mass_of_coarser (a := b) (hdp n), ha' n, hb' n]
    have h' := mul_le_mul_of_nonneg_left hn
      (mul_nonneg (mass_nonneg (μ := μ) a (D n) x) (mass_nonneg (μ := μ) b (D n) x))
    unfold cell
    convert h' using 1 <;> ring
  · refine Eventually.of_forall fun n => ?_
    rw [mul_one]
    exact le_mul_of_one_le_left (mass_nonneg (μ := μ) b (P n) x)
      (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)))

end LedrappierYoung.Block
