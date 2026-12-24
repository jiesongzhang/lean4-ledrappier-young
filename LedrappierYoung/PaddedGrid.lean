import LedrappierYoung.Blocks
import Mathlib.MeasureTheory.Function.Floor

/-!
# Shifted grids for bounded transverse coordinates

At any given point a suitable choice of half-cell shifts, one per coordinate,
keeps a whole small ball in the cell containing that point. The same finite
family of shifts works for all scales.
-/

namespace LedrappierYoung

private noncomputable def gridShift (i : Bool) : ℝ := if i then 1 / 2 else 0

private theorem gridShift_bounds (i : Bool) : 0 ≤ gridShift i ∧ gridShift i ≤ 1 := by
  cases i <;> norm_num [gridShift]

/-- One of the two shifted grids places the center in the middle half of a cell. -/
private theorem padded_shift {a : ℝ} (ha : 0 ≤ a) :
    ∃ i : Bool, ∀ y : ℝ, |y - a| < 1 / 8 → ⌊y + gridShift i⌋₊ = ⌊a + gridShift i⌋₊ := by
  have h : ∃ i : Bool, ∃ k : ℕ, (k : ℝ) + 1 / 4 ≤ a + gridShift i ∧
      a + gridShift i ≤ (k : ℝ) + 3 / 4 := by
    have hlo := Nat.floor_le ha
    have hhi := Nat.lt_floor_add_one a
    by_cases hl : a < (⌊a⌋₊ : ℝ) + 1 / 4
    · refine ⟨true, ⌊a⌋₊, ?_⟩
      norm_num [gridShift]
      constructor <;> linarith
    by_cases hu : (⌊a⌋₊ : ℝ) + 3 / 4 < a
    · refine ⟨true, ⌊a⌋₊ + 1, ?_⟩
      norm_num [gridShift]
      constructor <;> linarith
    · refine ⟨false, ⌊a⌋₊, ?_⟩
      simpa [gridShift] using And.intro (le_of_not_gt hl) (le_of_not_gt hu)
  obtain ⟨i, k, hl, hu⟩ := h
  have he (y : ℝ) (hy : |y - a| < 1 / 8) : ⌊y + gridShift i⌋₊ = k := by
    obtain ⟨hy₁, hy₂⟩ := abs_lt.mp hy
    have hle : (k : ℝ) ≤ y + gridShift i := by linarith
    exact (Nat.floor_eq_iff ((Nat.cast_nonneg k).trans hle)).mpr ⟨hle, by linarith⟩
  exact ⟨i, fun y hy => (he y hy).trans (he a (by norm_num)).symm⟩

private theorem shifted_diameter {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s)
    (he : ⌊a + s⌋₊ = ⌊b + s⌋₊) : |a - b| ≤ 1 := by
  have h₁ := Nat.floor_le (add_nonneg ha hs)
  have h₂ := Nat.floor_le (add_nonneg hb hs)
  have h₃ := Nat.lt_floor_add_one (a + s)
  have h₄ := Nat.lt_floor_add_one (b + s)
  rw [he] at h₁ h₃
  rw [abs_le]
  constructor <;> linarith only [h₁, h₂, h₃, h₄]

/-- A finite family of grids of diameter at most `r n`. Every center has
a choice of grid whose cell contains its ball of radius `r n / 8` in the
transverse coordinates. All codes depend only on those coordinates. -/
theorem padded_grid {m : ℕ} {X : Type} [MeasurableSpace X] {π : X → Fin m → ℝ}
    (hp : Measurable π) (hb : ∀ x, ‖π x‖ ≤ 1) {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) :
    ∃ Q : (Fin m → Bool) → ℕ → Block X,
      (∀ i n x y, (Q i n).read x = (Q i n).read y → dist (π x) (π y) ≤ r n) ∧
      (∀ n x, ∃ i, ∀ y, dist (π y) (π x) < r n / 8 → (Q i n).read y = (Q i n).read x) ∧
      (∀ i n x y, π x = π y → (Q i n).read x = (Q i n).read y) := by
  have hπ (x : X) (j : Fin m) : 0 ≤ π x j + 1 ∧ π x j + 1 ≤ 2 := by
    have h := (norm_le_pi_norm (π x) j).trans (hb x)
    rw [Real.norm_eq_abs, abs_le] at h
    constructor <;> linarith
  let N (n : ℕ) := ⌊2 / r n + 1⌋₊ + 1
  let q (i : Fin m → Bool) (n : ℕ) (x : X) (j : Fin m) : Fin (N n) :=
    ⟨⌊(π x j + 1) / r n + gridShift (i j)⌋₊, Nat.lt_succ_of_le (Nat.floor_mono
      (add_le_add (div_le_div_of_nonneg_right (hπ x j).2 (hr n).le) (gridShift_bounds _).2))⟩
  have hq (i : Fin m → Bool) (n : ℕ) : Measurable (q i n) := by
    have emb : MeasurableEmbedding (@Fin.val (N n)) :=
      ⟨Fin.val_injective, measurable_of_countable _, fun _ _ => (Set.to_countable _).measurableSet⟩
    refine Measurable.of_eval fun j => emb.measurable_comp_iff.mp ?_
    exact ((((hp.eval (a := j)).add_const 1).div_const (r n)).add_const (gridShift (i j))).nat_floor
  let Q (i : Fin m → Bool) (n : ℕ) : Block X :=
    ⟨Fin m → Fin (N n), inferInstance, inferInstance, inferInstance, q i n, hq i n⟩
  have hpos (n : ℕ) (x : X) (j : Fin m) : 0 ≤ (π x j + 1) / r n :=
    div_nonneg (hπ x j).1 (hr n).le
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro i n x y hxy
    change q i n x = q i n y at hxy
    rw [dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (hr n).le).mpr fun j => ?_
    rw [Pi.sub_apply, Real.norm_eq_abs]
    have h := shifted_diameter (hpos n x j) (hpos n y j) (gridShift_bounds (i j)).1
      (Fin.ext_iff.mp (congrFun hxy j))
    rwa [div_sub_div_same, add_sub_add_right_eq_sub, abs_div, abs_of_pos (hr n),
      div_le_iff₀ (hr n), one_mul] at h
  · intro n x
    choose i hi using fun j => padded_shift (hpos n x j)
    refine ⟨i, fun y hy => ?_⟩
    change q i n y = q i n x
    funext j
    apply Fin.ext
    apply hi j
    rw [div_sub_div_same, add_sub_add_right_eq_sub, abs_div, abs_of_pos (hr n),
      div_lt_iff₀ (hr n), ← Real.dist_eq]
    linarith only [(dist_le_pi_dist (π y) (π x) j).trans_lt hy]
  · intro i n x y hxy
    change q i n x = q i n y
    funext j
    apply Fin.ext
    simp only [q, hxy]

end LedrappierYoung
