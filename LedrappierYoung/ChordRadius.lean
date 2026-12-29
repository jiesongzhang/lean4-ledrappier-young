import LedrappierYoung.BackwardTube

/-!
# A common radius for chord distortion and backward tracking

A small initial radius both fits a prescribed tracking tube and keeps
the relative Hölder errors below one half. The errors at later times
form a summable geometric sequence.
-/

open Metric

namespace LedrappierYoung

variable {α g ε K B δ v η r : ℝ}

theorem chord_radius (hα : 0 < α) (hg : 0 < g) (hε : 0 < ε) (hK : 0 < K)
    (hB : 0 < B) (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ B * r ≤ δ ∧
      (∀ n : ℕ, 0 < scale (-g) n * r ∧ scale (-g) n * r ≤ 1) ∧
      (∀ n : ℕ, 0 ≤ K * ε * (scale (-g) n * r) ^ α ∧
        K * ε * (scale (-g) n * r) ^ α ≤ 1 / 2) ∧
      Summable (fun n : ℕ => K * ε * (scale (-g) n * r) ^ α) := by
  let d := 1 / 2 / (K * ε)
  have hd : 0 < d := by unfold d; positivity
  let r := min 1 (min (δ / B) (d ^ α⁻¹))
  have hr : 0 < r := lt_min zero_lt_one
    (lt_min (div_pos hδ hB) (Real.rpow_pos_of_pos hd _))
  have hr' : r ≤ 1 := min_le_left _ _
  have hsmall : r ≤ δ / B ∧ r ≤ d ^ α⁻¹ := le_min_iff.mp (min_le_right (1 : ℝ) _)
  have herr : K * ε * r ^ α ≤ 1 / 2 := (le_div_iff₀' (mul_pos hK hε)).mp
    ((Real.le_rpow_inv_iff_of_pos hr.le hd.le hα).mp hsmall.2)
  have hs (n : ℕ) : scale (-g) n * r ≤ r :=
    mul_le_of_le_one_left hr.le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (neg_nonpos.mpr hg.le)))
  refine ⟨r, hr, hr', (le_div_iff₀' hB).mp hsmall.1,
    fun n => ⟨mul_pos (scale_pos _ _) hr, (hs n).trans hr'⟩, ?_, ?_⟩
  · intro n
    have hp := (mul_pos (scale_pos (-g) n) hr).le
    exact ⟨mul_nonneg (mul_pos hK hε).le (Real.rpow_nonneg hp _),
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hp (hs n) hα.le)
        (mul_pos hK hε).le).trans herr⟩
  · have he : (fun n : ℕ => K * ε * (scale (-g) n * r) ^ α) =
        fun n : ℕ => K * ε * r ^ α * Real.exp (-g * α) ^ n := by
      funext n
      rw [Real.mul_rpow (scale_pos _ _).le hr.le, scale, ← Real.exp_mul,
        mul_assoc (n : ℝ), Real.exp_nat_mul]
      ring
    rw [he]
    exact (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hg) hα))).mul_left _

/-- Absorb the growth of chart distortion into the faster contraction rate. -/
theorem chord_tracking (hf : v + η ≤ g) (hB : 0 < B) (hr : 0 < r)
    (h : B * r ≤ δ) (n : ℕ) :
    B * scale η n * (scale (-g) n * r) ≤ δ * scale (-v) n := by
  rw [mul_comm (scale (-g) n) r, mul_mul_mul_comm, scale, scale,
    ← Real.exp_add, ← mul_add]
  exact mul_le_mul h (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (by linarith only [hf]) (Nat.cast_nonneg n))) (Real.exp_pos _).le
    ((mul_pos hB hr).le.trans h)

/-- The backward image of a parametrized tracking disk lies in the tube
based at the backward iterate of its centre. -/
theorem range_subset_pullTube {X S : Type} [MetricSpace X] [MetricSpace S] [Zero S]
    {T : X ≃ X} {x : X} {j : S → X}
    (h : ∀ n : ℕ, ∀ s ∈ ball (0 : S) r,
      dist (T.symm^[n] x) (T.symm^[n] (j s)) ≤ δ * scale (-v) n) (n : ℕ) :
    Set.range (fun s : ball (0 : S) r => T.symm^[n] (j s)) ⊆
      pullTube T v δ n (T.symm^[n] x) := by
  rintro _ ⟨s, rfl⟩ i
  have hx := congrArg (T.symm^[i]) (T.right_inv.iterate n x)
  have hs := congrArg (T.symm^[i]) (T.right_inv.iterate n (j s))
  exact (congrArg₂ dist hx hs).trans_le (h i s s.property)

end LedrappierYoung
