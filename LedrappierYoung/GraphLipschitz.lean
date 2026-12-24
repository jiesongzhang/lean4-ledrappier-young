import LedrappierYoung.WeightedOrbit

/-!
# Lipschitz dependence on the initial horizontal coordinate

For two solutions in the weighted unit ball the contraction estimate
controls every vertical coordinate and every horizontal coordinate after
time zero. The supremum of their distances is therefore determined by
the initial horizontal distance.
-/

open Metric

namespace LedrappierYoung

variable {S V : Type} [NormedAddCommGroup S] [NormedAddCommGroup V]
    [NormedSpace ℝ S] [NormedSpace ℝ V]
    {z u v : ℕ → S × V} {F : ℕ → S × V → S × V} {B : ℕ → V →L[ℝ] V} {g r κ R : ℝ}
    (gap : WeightGap g r κ R) (hinj : ∀ n, Function.Injective (B n)) (hR : ∀ n, ‖B n‖ ≤ R)
    (hstep : ∀ n, ∀ p ∈ closedBall (z n) (scale (-g) n),
      ∀ q ∈ closedBall (z n) (scale (-g) n),
        dist (F n p).1 (F n q).1 ≤ Real.exp (-r) * dist p q ∧
        dist (p.2 - B n (F n p).2) (q.2 - B n (F n q).2) ≤ κ * dist p q)
    (hu : ∀ n, ‖u n‖ ≤ 1) (hv : ∀ n, ‖v n‖ ≤ 1)
    (hu' : ∀ n, F n (offset g n (z n) (u n)) = offset g (n + 1) (z (n + 1)) (u (n + 1)))
    (hv' : ∀ n, F n (offset g n (z n) (v n)) = offset g (n + 1) (z (n + 1)) (v (n + 1)))
include gap hinj hR hstep hu hv hu' hv'

private theorem weighted_cross_bound {d : ℝ} (hd : ∀ n, dist (u n) (v n) ≤ d) (n : ℕ) :
    dist (u (n + 1)).1 (v (n + 1)).1 ≤ max (Real.exp (g - r)) (κ + R * Real.exp (-g)) * d ∧
    dist (u n).2 (v n).2 ≤ max (Real.exp (g - r)) (κ + R * Real.exp (-g)) * d := by
  obtain ⟨hf, he⟩ := hstep n _ (offset_mem _ _ _ (hu n)) _ (offset_mem _ _ _ (hv n))
  have h := weightedUpdate_dist (z' := z (n + 1)) gap.nonneg (hR n) (hd n) (hd (n + 1)) hf he
  rw [(weightedUpdate_eq (hinj n)).mpr (hu' n), (weightedUpdate_eq (hinj n)).mpr (hv' n),
    Prod.dist_eq, max_le_iff] at h
  exact h

/-- The solution map from the prescribed initial horizontal displacement
to any weighted displacement is 1-Lipschitz. -/
theorem weighted_lipschitz : ∀ n, dist (u n) (v n) ≤ dist (u 0).1 (v 0).1 := by
  let q := max (Real.exp (g - r)) (κ + R * Real.exp (-g))
  have hq : q < 1 := max_lt (Real.exp_lt_one_iff.mpr (sub_neg.mpr gap.fast)) gap.vertical
  let d := ⨆ n, dist (u n) (v n)
  have hb : BddAbove (Set.range fun n => dist (u n) (v n)) := by
    refine ⟨2, Set.forall_mem_range.mpr fun n => ?_⟩
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans ((add_le_add (hu n) (hv n)).trans_eq (by norm_num))
  have hd (n : ℕ) : dist (u n) (v n) ≤ d := le_ciSup hb n
  have h := weighted_cross_bound gap hinj hR hstep hu hv hu' hv' hd
  have hm : d ≤ max (dist (u 0).1 (v 0).1) (q * d) := by
    apply ciSup_le
    intro n
    rw [Prod.dist_eq]
    cases n with
    | zero => exact max_le_max le_rfl (h 0).2
    | succ n => exact (max_le (h n).1 (h (n + 1)).2).trans (le_max_right _ _)
  have hbound : d ≤ dist (u 0).1 (v 0).1 := by
    by_contra! hlt
    exact (max_lt hlt (mul_lt_of_lt_one_left (dist_nonneg.trans_lt hlt) hq)).not_ge hm
  exact fun n => (hd n).trans hbound

/-- In particular the vertical graph at time zero, and every subsequent
weighted vertical coordinate, has a Lipschitz constant strictly below one. -/
theorem weighted_vertical (n : ℕ) :
    dist (u n).2 (v n).2 ≤
      max (Real.exp (g - r)) (κ + R * Real.exp (-g)) * dist (u 0).1 (v 0).1 := by
  have hd := weighted_lipschitz gap hinj hR hstep hu hv hu' hv'
  exact (weighted_cross_bound gap hinj hR hstep hu hv hu' hv' hd n).2

end LedrappierYoung
