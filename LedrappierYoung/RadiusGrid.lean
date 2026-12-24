import LedrappierYoung.AdaptiveGrid

/-!
# A dyadic coding below a prescribed radius

The logarithmic variation of the radius bounds the jumps in dyadic
resolution. This gives finite branching even when the radii have no
uniform positive lower bound.
-/

open scoped NNReal

namespace LedrappierYoung.Recurrent

/-- A bi-Lipschitz coordinate admits a measurable grid with bounded
branching and atoms smaller than the local radius. -/
theorem radius_grid {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : X ≃ X} {m : ℕ} {π : X → Fin m → ℝ} {K J L : ℝ≥0} {ρ : X → ℝ} {ζ : ℝ}
    (hT : LipschitzWith L T) (hπ : LipschitzWith K π) (hj : AntilipschitzWith J π)
    (hm : Measurable ρ) (hp : ∀ x, 0 < ρ x) (hs : ∀ x, ρ x ≤ 1)
    (hd : ∀ x, |Real.log (ρ (T x)) - Real.log (ρ x)| ≤ ζ) :
    ∃ w : X → ℕ × (Fin m → ℤ), Measurable w ∧ BoundedBranches T w ∧
      ∀ x y, w x = w y → dist x y ≤ ρ x := by
  let R := max 1 (J : ℝ)
  have hr : 1 ≤ R := le_max_left _ _
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c (x : X) := (Real.log R - Real.log (ρ x)) / Real.log 2
  let k (x : X) := ⌊c x⌋₊ + 1
  have hk : Measurable k :=
    ((hm.log.const_sub (Real.log R)).div_const (Real.log 2)).nat_floor.add_const 1
  have hround (x : X) : c x ≤ k x ∧ (k x : ℝ) ≤ c x + 1 := by
    have hn : 0 ≤ c x := div_nonneg (sub_nonneg.mpr
      ((Real.log_nonpos (hp x).le (hs x)).trans (Real.log_nonneg hr))) hl.le
    simp only [k, Nat.cast_add, Nat.cast_one]
    exact ⟨(Nat.lt_floor_add_one _).le, add_le_add (Nat.floor_le hn) le_rfl⟩
  obtain ⟨d, hδ⟩ := exists_nat_gt (ζ / Real.log 2 + 1)
  have hjump (x : X) : k x ≤ k (T x) + d ∧ k (T x) ≤ k x + d := by
    have h : |c x - c (T x)| ≤ ζ / Real.log 2 := by
      unfold c
      rw [← sub_div, sub_sub_sub_cancel_left, abs_div, abs_of_pos hl]
      exact div_le_div_of_nonneg_right (hd x) hl.le
    constructor <;> apply (Nat.cast_le (α := ℝ)).mp <;> rw [Nat.cast_add _ d] <;>
      linarith only [abs_le.mp h, hround x, hround (T x), hδ]
  refine ⟨grid k π 0, grid_measurable hk hπ.continuous.measurable 0,
    grid_branches hT hπ hj hjump 0, fun x y he => (grid_small hj he).trans ?_⟩
  apply (div_le_iff₀ (by positivity)).mpr
  refine (le_max_right 1 (J : ℝ)).trans ?_
  have hpos := hp x
  apply (Real.log_le_log_iff (zero_lt_one.trans_le hr) (by positivity)).mp
  rw [Real.log_mul hpos.ne' (by positivity), Real.log_pow]
  exact sub_le_iff_le_add'.mp ((div_le_iff₀ hl).mp (hround x).1)

end LedrappierYoung.Recurrent
