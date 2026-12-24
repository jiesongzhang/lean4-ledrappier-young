import LedrappierYoung.Branching
import Mathlib.MeasureTheory.Function.Floor

/-!
# Dyadic grids with variable resolution

Record the dyadic level as part of the symbol. A bounded jump in level
leaves uniformly many choices for the next symbol when the dynamics and
the coordinate map satisfy Lipschitz bounds.
-/

open scoped NNReal

namespace LedrappierYoung.Recurrent

/-- A common translation of the unit grid after rescaling the coordinates. -/
noncomputable def grid {X : Type} {m : ℕ} (k : X → ℕ) (π : X → Fin m → ℝ)
    (t : ℝ) (x : X) : ℕ × (Fin m → ℤ) :=
  (k x, fun j => ⌊(2 : ℝ) ^ k x * π x j - t⌋)

variable {X : Type} {m : ℕ} {k : X → ℕ} {π : X → Fin m → ℝ}

theorem grid_measurable [MeasurableSpace X] (hk : Measurable k) (hπ : Measurable π) (t : ℝ) :
    Measurable (grid k π t) := by
  have hp := (measurable_of_countable (fun n : ℕ => (2 : ℝ) ^ n)).comp hk
  exact hk.prodMk (Measurable.of_eval fun j =>
    ((hp.mul (hπ.eval (a := j))).sub_const t).floor)

private theorem same_digit {a b w t : ℝ} (hw : 0 < w) (he : ⌊w * a - t⌋ = ⌊w * b - t⌋) :
    dist a b ≤ 1 / w := by
  have h := Int.floor_eq_iff.mp he
  rw [Real.dist_eq, le_div_iff₀ hw, ← abs_of_pos hw, ← abs_mul, abs_le]
  constructor <;>
    linarith only [h.1, h.2, Int.floor_le (w * b - t), Int.lt_floor_add_one (w * b - t)]

variable [MetricSpace X] {J K L : ℝ≥0} {T : X ≃ X} {t : ℝ}

/-- A shared symbol fixes the level and the cube of side length `2^(-k)`. -/
theorem grid_small (hj : AntilipschitzWith J π) {x y : X} (he : grid k π t x = grid k π t y) :
    dist x y ≤ (J : ℝ) / (2 : ℝ) ^ k x := by
  have hk : k x = k y := congrArg Prod.fst he
  have hp : dist (π x) (π y) ≤ 1 / (2 : ℝ) ^ k x := by
    refine (dist_pi_le_iff (by positivity)).mpr fun j => ?_
    have h : ⌊(2 : ℝ) ^ k x * π x j - t⌋ = ⌊(2 : ℝ) ^ k y * π y j - t⌋ :=
      congrFun (congrArg Prod.snd he) j
    rw [← hk] at h
    exact same_digit (by positivity) h
  simpa only [mul_one_div] using (hj.le_mul_dist x y).trans
    (mul_le_mul_of_nonneg_left hp J.coe_nonneg)

private theorem floor_offset {a b : ℝ} {N : ℤ} (h : |a - b| ≤ (N : ℝ)) :
    ⌊a⌋ - ⌊b⌋ ∈ Finset.Icc (-N) N := by
  obtain ⟨hl, hu⟩ := abs_le.mp h
  have hl' := Int.floor_mono (show b - (N : ℝ) ≤ a by linarith)
  have hu' := Int.floor_mono (show a ≤ b + (N : ℝ) by linarith)
  rw [Int.floor_sub_intCast] at hl'
  rw [Int.floor_add_intCast] at hu'
  rw [Finset.mem_Icc]
  omega

/-- The next resolution lies in a finite interval. At each such resolution,
use the image of one representative as the centre for the digit offsets. -/
theorem grid_branches (hT : LipschitzWith L T) (hπ : LipschitzWith K π)
    (hj : AntilipschitzWith J π) {d : ℕ}
    (h : ∀ x, k x ≤ k (T x) + d ∧ k (T x) ≤ k x + d) (t : ℝ) :
    BoundedBranches T (grid k π t) := by
  obtain ⟨N, hN⟩ := exists_int_gt ((2 : ℝ) ^ d * (K * (L * (J : ℝ))))
  let offsets : Finset (Fin m → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-N) N
  refine ⟨(2 * d + 1) * offsets.card, fun i => ?_⟩
  by_cases hi : ∃ x, grid k π t x = i
  · obtain ⟨x, rfl⟩ := hi
    let levels := Finset.Icc (k x - d) (k x + d)
    let centre (n : ℕ) (j : Fin m) := ⌊(2 : ℝ) ^ n * π (T x) j - t⌋
    let next (p : ℕ × (Fin m → ℤ)) := (p.1, p.2 + centre p.1)
    refine ⟨(levels ×ˢ offsets).image next, Finset.card_image_le.trans ?_, ?_⟩
    · rw [Finset.card_product]
      apply Nat.mul_le_mul_right
      unfold levels
      rw [Nat.card_Icc]
      omega
    intro y hy
    let z : Fin m → ℤ := (grid k π t (T y)).2 - centre (k (T y))
    refine Finset.mem_image.mpr ⟨(k (T y), z), Finset.mem_product.mpr ⟨?_, ?_⟩,
      Prod.ext rfl (sub_add_cancel _ _)⟩
    · have hk : k y = k x := congrArg Prod.fst hy
      change k (T y) ∈ Finset.Icc (k x - d) (k x + d)
      rw [← hk, Finset.mem_Icc]
      exact ⟨Nat.sub_le_iff_le_add.mpr (h y).1, (h y).2⟩
    · refine Fintype.mem_piFinset.mpr fun j => ?_
      apply floor_offset
      rw [sub_sub_sub_cancel_right, ← mul_sub, abs_mul, abs_of_pos (by positivity), ← Real.dist_eq]
      have hdist := (dist_le_pi_dist (π (T y)) (π (T x)) j).trans
        (hπ.dist_le_mul_of_le (hT.dist_le_mul_of_le (grid_small hj hy)))
      calc
        _ ≤ (2 : ℝ) ^ (k y + d) * (K * (L * ((J : ℝ) / 2 ^ k y))) :=
          mul_le_mul (pow_le_pow_right₀ (by norm_num) (h y).2) hdist dist_nonneg (by positivity)
        _ = (2 : ℝ) ^ d * (K * (L * (J : ℝ))) := by rw [pow_add]; field_simp
        _ ≤ _ := hN.le
  · exact ⟨∅, by simp, fun y hy => (hi ⟨y, hy⟩).elim⟩

end LedrappierYoung.Recurrent
