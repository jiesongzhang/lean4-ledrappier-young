import LedrappierYoung.SplitStep

/-!
# The weighted update for two adjacent times

The fast coordinate is solved at the later index and the remaining
coordinates at the earlier one. Exponential rescaling gives a uniform
contraction estimate for this mixed update.
-/

namespace LedrappierYoung

variable {S V : Type} [NormedAddCommGroup S] [NormedAddCommGroup V]
    [NormedSpace ℝ S] [NormedSpace ℝ V]

/-- Restore the displacement at index `n` to its original scale. -/
noncomputable def offset (g : ℝ) (n : ℕ) (z u : S × V) := z + scale (-g) n • u

theorem offset_dist (g : ℝ) (n : ℕ) (z u v : S × V) :
    dist (offset g n z u) (offset g n z v) = scale (-g) n * dist u v := by
  rw [offset, offset, dist_add_left, dist_smul₀, Real.norm_of_nonneg (scale_pos _ _).le]

/-- Update the fast component at `n + 1` and the complementary component at `n`. -/
noncomputable def weightedUpdate (F : S × V → S × V) (B : V →L[ℝ] V)
    (g : ℝ) (n : ℕ) (z z' u v : S × V) : S × V :=
  (scale g (n + 1) • ((F (offset g n z u)).1 - z'.1),
    scale g n • (((offset g n z u).2 - B (F (offset g n z u)).2) +
      B (offset g (n + 1) z' v).2 - z.2))

variable {F : S × V → S × V} {B : V →L[ℝ] V} {g r κ R d : ℝ}
    {n : ℕ} {z z' u v u' v' : S × V}

/-- The maximum metric combines the fast contraction with the error
of the approximate inverse and its weighted next-coordinate term. -/
theorem weightedUpdate_dist (hκ : 0 ≤ κ) (hB : ‖B‖ ≤ R)
    (hu : dist u u' ≤ d) (hv : dist v v' ≤ d)
    (hf : dist (F (offset g n z u)).1 (F (offset g n z u')).1 ≤
      Real.exp (-r) * dist (offset g n z u) (offset g n z u'))
    (he : dist ((offset g n z u).2 - B (F (offset g n z u)).2)
      ((offset g n z u').2 - B (F (offset g n z u')).2) ≤
      κ * dist (offset g n z u) (offset g n z u')) :
    dist (weightedUpdate F B g n z z' u v) (weightedUpdate F B g n z z' u' v') ≤
      max (Real.exp (g - r)) (κ + R * Real.exp (-g)) * d := by
  have h₀ : dist (offset g n z u) (offset g n z u') ≤ scale (-g) n * d := by
    rw [offset_dist]
    exact mul_le_mul_of_nonneg_left hu (scale_pos _ _).le
  have h₁ : dist (offset g (n + 1) z' v).2 (offset g (n + 1) z' v').2 ≤
      scale (-g) (n + 1) * d := by
    have h := (offset_dist g (n + 1) z' v v').le.trans
      (mul_le_mul_of_nonneg_left hv (scale_pos _ _).le)
    rw [Prod.dist_eq] at h
    exact (le_max_right _ _).trans h
  rw [Prod.dist_eq, max_mul_of_nonneg _ _ (dist_nonneg.trans hu)]
  apply max_le_max
  · have hf' := hf.trans (mul_le_mul_of_nonneg_left h₀ (Real.exp_pos _).le)
    simp only [weightedUpdate, dist_smul₀, Real.norm_of_nonneg (scale_pos _ _).le, dist_sub_right]
    refine (mul_le_mul_of_nonneg_left hf' (scale_pos _ _).le).trans_eq ?_
    rw [← mul_assoc, ← mul_assoc, scale, scale, ← Real.exp_add, ← Real.exp_add]
    congr 2
    push_cast
    ring
  · have he' := he.trans (mul_le_mul_of_nonneg_left h₀ hκ)
    have hB' := (B.dist_le_opNorm _ _).trans (mul_le_mul hB h₁ dist_nonneg
      ((norm_nonneg _).trans hB))
    simp only [weightedUpdate, dist_smul₀, Real.norm_of_nonneg (scale_pos _ _).le, dist_sub_right]
    refine (mul_le_mul_of_nonneg_left
      ((dist_add_add_le _ _ _ _).trans (add_le_add he' hB')) (scale_pos _ _).le).trans_eq ?_
    have hsame : scale g n * scale (-g) n = 1 := by
      rw [scale, scale, ← Real.exp_add, mul_neg, add_neg_cancel, Real.exp_zero]
    have hnext : scale g n * scale (-g) (n + 1) = Real.exp (-g) := by
      rw [scale, scale, ← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [mul_add, mul_left_comm (scale g n) κ, mul_left_comm (scale g n) R,
      ← mul_assoc (scale g n), hsame, ← mul_assoc (scale g n), hnext]
    ring

/-- A reference orbit needs no correction. -/
theorem weightedUpdate_zero (hz : F z = z') :
    weightedUpdate F B g n z z' 0 0 = 0 := by
  simp [weightedUpdate, offset, hz]

private theorem scale_sub_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y t : E} : scale g n • (x - y) = t ↔ x = y + scale (-g) n • t := by
  have hi : scale g n = (scale (-g) n)⁻¹ := by
    rw [scale, scale, mul_neg, Real.exp_neg, inv_inv]
  rw [hi, inv_smul_eq_iff₀ (scale_pos _ _).ne', sub_eq_iff_eq_add']

/-- Injectivity of the approximate inverse makes the fixed point equation
equivalent to the original orbit equation in both components. -/
theorem weightedUpdate_eq (hB : Function.Injective B) :
    weightedUpdate F B g n z z' u v = (v.1, u.2) ↔
      F (offset g n z u) = offset g (n + 1) z' v := by
  rw [weightedUpdate, Prod.mk.injEq, scale_sub_eq, scale_sub_eq, Prod.ext_iff]
  change _ ∧ _ = (offset g n z u).2 ↔ _
  rw [← eq_sub_iff_add_eq, sub_right_inj, hB.eq_iff]
  rfl

end LedrappierYoung
