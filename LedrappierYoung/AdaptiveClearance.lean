import LedrappierYoung.AdaptiveGrid
import LedrappierYoung.GridCut
import LedrappierYoung.LevelGrowth
import LedrappierYoung.LeafClearance

/-!
# Boundary clearance for a countable adaptive partition

A common translation avoids all digit boundaries at a subexponential
cost. The grid resolution itself may be arbitrarily high and need not
have finite mean. Its bounded jumps and recurrence control its growth
along typical orbits.
-/

open MeasureTheory Filter Set InvariantGraphs SmoothDynamics.Subordinate
open SmoothDynamics.FastLeaves
open scoped NNReal

namespace LedrappierYoung.Recurrent

variable {X : Type} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ X} {U : Set X} {s : ℝ} {m d : ℕ}

/-- A faster backward test gives clearance at every larger exponent. -/
theorem ClearPast.mono {I : Type} {a : X → I} (ha : ClearPast μ T a U s)
    {t : ℝ} (hst : s ≤ t) : ClearPast μ T a U t := by
  filter_upwards [ha] with x hx
  obtain ⟨δ, hd, h⟩ := hx
  refine ⟨δ, hd, fun y hy hf hc => h y hy (leaf_antitone hst hf) fun n => ?_⟩
  exact (hc n).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (neg_le_neg hst) (Nat.cast_nonneg _))) hd.le)

private theorem clearance_product {B C K s : ℝ} (hb : 0 < B) (hc : 0 < C) (hk : 0 ≤ K)
    (n : ℕ) :
    B * scale (s/2) n * (K * (C / (B * (K+1)) * scale (-s) n)) < C * scale (-(s/2)) n := by
  have h : K * (C / (B * (K+1))) < C / B := by
    field_simp
    linarith
  rw [← mul_assoc K]
  apply (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right h (scale_pos _ _))
    (mul_pos hb (scale_pos _ _))).trans_eq
  have he : scale (s/2) n * scale (-s) n = scale (-(s/2)) n := by
    rw [scale, scale, scale, ← Real.exp_add]
    congr 1
    ring
  rw [← he]
  field_simp

variable [IsProbabilityMeasure μ] [BorelSpace X] {π : X → Fin m → ℝ} {k : X → ℕ}
    {K J L : ℝ≥0}

/-- Pass from the level observation to a genuine metric partition. -/
theorem clear_grid (hi : Ergodic T.symm μ) (hs : 0 < s)
    (hk : Measurable k) (hd : ∀ x, k x ≤ k (T x) + d)
    (hclear : ClearPast μ T k U s) (hπ : LipschitzWith K π) :
    ∃ t, ClearPast μ T (grid k π t) U s := by
  let g (x : X) (j : Fin m) := (2:ℝ) ^ k x * π x j
  have hg : Measurable g := Measurable.of_eval fun j =>
    ((measurable_of_countable (fun i : ℕ => (2:ℝ) ^ i)).comp hk).mul
      (hπ.continuous.measurable.eval (a := j))
  obtain ⟨t, ht⟩ := grid_cut hi.toMeasurePreserving hg (half_pos hs)
  have hj (x) : k (T.symm x) ≤ k x + d := by simpa using hd (T.symm x)
  refine ⟨t, ?_⟩
  filter_upwards [ht, hclear, level_growth hi hk hj (half_pos hs)] with x hx hc hB
  obtain ⟨B, hb, hbound⟩ := hB
  obtain ⟨C, hC, hcut⟩ := hx
  obtain ⟨δ, hδ, h⟩ := hc
  let b := C / (B * ((K:ℝ)+1))
  have hpos : 0 < b := by unfold b; positivity
  refine ⟨min δ b, lt_min hδ hpos, fun y hy hf hd' => ?_⟩
  have he := h y hy hf (fun n => (hd' n).trans
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (scale_pos _ _).le))
  funext n
  apply Prod.ext (congrFun he n)
  funext j
  apply hcut n j (g (T.symm^[n] y) j)
  have hkn : k (T.symm^[n] y) = k (T.symm^[n] x) := (congrFun he n).symm
  have hdist := (hd' n).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (scale_pos _ _).le)
  unfold g
  rw [hkn, ← mul_sub, abs_mul, abs_of_pos (by positivity), abs_sub_comm, ← Real.dist_eq]
  refine lt_of_le_of_lt (mul_le_mul (hbound n) ?_ dist_nonneg
    (mul_pos hb (scale_pos _ _)).le) (clearance_product hb hC K.coe_nonneg n)
  exact (dist_le_pi_dist _ _ _).trans ((hπ.dist_le_mul _ _).trans
    (mul_le_mul_of_nonneg_left hdist K.coe_nonneg))

/-- The observation has countable range, controlled diameter, bounded
branching and positive backward clearance on the chosen regular set. -/
theorem exists_adaptive (hi : Ergodic T.symm μ) (hs : 0 < s)
    (hk : Measurable k) (hd : ∀ x, k x ≤ k (T x) + d ∧ k (T x) ≤ k x + d)
    (hclear : ClearPast μ T k U s) (hT : LipschitzWith L T)
    (hπ : LipschitzWith K π) (hj : AntilipschitzWith J π) :
    ∃ a : X → ℕ × (Fin m → ℤ), Measurable a ∧ BoundedBranches T a ∧
      (∀ x y, a x = a y → dist x y ≤ (J:ℝ) / 2 ^ k x) ∧ ClearPast μ T a U s := by
  obtain ⟨t, ht⟩ := clear_grid hi hs hk (fun x => (hd x).1) hclear hπ
  exact ⟨grid k π t, grid_measurable hk hπ.continuous.measurable t,
    grid_branches hT hπ hj hd t, fun _ _ he => grid_small hj he, ht⟩

end LedrappierYoung.Recurrent
