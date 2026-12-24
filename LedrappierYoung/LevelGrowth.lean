import LedrappierYoung.ReturnShrink

/-!
# Subexponential growth of adaptive grid resolutions

A measurable integer level with bounded upward jumps grows sublinearly
along a typical orbit. A return to a single level just before time n
bounds the remaining increase. No integrability of the level is required.
-/

open Filter Set MeasureTheory SmoothDynamicsErgodic

namespace LedrappierYoung.Recurrent

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {F : X → X} {k : X → ℕ}

theorem level_growth (ht : Ergodic F μ) (hk : Measurable k) {d : ℕ}
    (hd : ∀ x, k (F x) ≤ k x + d) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ x ∂μ, ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, (2 : ℝ) ^ k (F^[n] x) ≤ B * scale r n := by
  obtain ⟨j, hj⟩ : ∃ j : ℕ, 0 < μ (k ⁻¹' {j}) := by
    by_contra! h
    have hz := measure_iUnion_null fun j => nonpos_iff_eq_zero.mp (h j)
    rw [← preimage_iUnion, iUnion_of_singleton, preimage_univ, measure_univ] at hz
    exact one_ne_zero hz
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let M := d * Real.log 2 + 1
  have hM : 0 < M := by unfold M; positivity
  obtain ⟨u, hu, hu'⟩ := exists_between
    (max_lt zero_lt_one (sub_lt_self (1:ℝ) (div_pos hr hM)))
  obtain ⟨hu₀, hu₁⟩ := max_lt_iff.mp hu
  have hrate : (1-u)*M < r := (lt_div_iff₀ hM).mp (by linarith)
  have jump (x : X) (m n : ℕ) (hm : m ≤ n) :
      (k (F^[n] x) : ℝ) ≤ k (F^[m] x) + (n - (m:ℝ)) * d := by
    induction n, hm using Nat.le_induction with
    | base => simp
    | succ n _ ih =>
      rw [Function.iterate_succ_apply', Nat.cast_succ]
      have h : (k (F (F^[n] x)) : ℝ) ≤ k (F^[n] x) + (d : ℝ) := by exact_mod_cast hd _
      linarith
  filter_upwards [ReturnWindow.ae_hit ht (hk (measurableSet_singleton j)) hj] with x hx
  have hb : BddAbove (range fun n : ℕ => k (F^[n] x) * Real.log 2 - n * r) := by
    apply IsBoundedUnder.bddAbove_range
    refine ⟨(j:ℝ) * Real.log 2, eventually_map.mpr ?_⟩
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (hx u 1 hu₀ hu')] with n hn
    obtain ⟨m, hm, hm', hmem⟩ := hn
    rw [one_mul] at hm'
    have hjump := jump x m n (Nat.cast_lt.mp hm').le
    rw [show k (F^[m] x) = j from hmem] at hjump
    have hdM : (d:ℝ) * Real.log 2 ≤ M := le_add_of_nonneg_right zero_le_one
    have h₁ := mul_le_mul_of_nonneg_left hdM (sub_nonneg.mpr hm'.le)
    have h₂ := mul_lt_mul_of_pos_right hm hM
    have h₃ := mul_le_mul_of_nonneg_left hrate.le (Nat.cast_nonneg (α := ℝ) n)
    linarith only [mul_le_mul_of_nonneg_right hjump hl.le, h₁, h₂, h₃]
  obtain ⟨C, hC⟩ := hb
  refine ⟨Real.exp C, Real.exp_pos _, fun n => ?_⟩
  rw [scale, ← Real.exp_add, ← Real.exp_log (show (0:ℝ) < 2 by norm_num), ← Real.exp_nat_mul,
    Real.exp_le_exp]
  exact sub_le_iff_le_add.mp (hC (mem_range_self n))

end LedrappierYoung.Recurrent
