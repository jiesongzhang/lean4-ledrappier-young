import LedrappierYoung.ProfileRank

/-!
# A measurable cutoff below the positive spectrum

For a finite spectrum each positive exponent contributes at most its
multiplicity to a difference quotient of the profile. When the quotient
reaches the positive rank, all positive exponents of nonzero multiplicity
must be at least the threshold.
-/

open Filter Set
open scoped Topology Classical

namespace LedrappierYoung

private def rankAt (F : ℝ → ℝ) (n : ℕ) : Prop :=
  ((n : ℝ) + 1) * (F 0 - F ((n : ℝ) + 1)⁻¹) = (profileRank F : ℝ)

private theorem exists_cut (F : ℝ → ℝ) :
    ∃ n, rankAt F n ∨ ¬ ∃ j, rankAt F j := by
  by_cases h : ∃ n, rankAt F n
  · obtain ⟨n, hn⟩ := h
    exact ⟨n, .inl hn⟩
  · exact ⟨0, .inr h⟩

/-- First reciprocal threshold whose difference quotient reaches the
positive rank. Return zero if no such threshold exists. -/
noncomputable def profileCut (F : ℝ → ℝ) : ℕ :=
  Nat.find (exists_cut F)

theorem measurable_profileCut {X : Type} [MeasurableSpace X] {f : X → ℝ → ℝ}
    (hm : ∀ s, Measurable (fun x => f x s)) :
    Measurable (fun x => profileCut (f x)) := by
  have hr : Measurable fun x => (profileRank (f x) : ℝ) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (measurable_profileRank hm)
  have ha (n : ℕ) : MeasurableSet {x | rankAt (f x) n} :=
    measurableSet_eq_fun (measurable_const.mul ((hm 0).sub (hm ((n : ℝ) + 1)⁻¹))) hr
  have hb : MeasurableSet {x | ¬ ∃ n, rankAt (f x) n} := by
    rw [← compl_ofPred, ofPred_exists]
    exact (MeasurableSet.iUnion ha).compl
  exact measurable_find (p := fun x n => rankAt (f x) n ∨ ¬ ∃ j, rankAt (f x) j)
    (fun x => exists_cut (f x)) (fun n => (ha n).union hb)

/-- The recovered threshold is at most every positive exponent of
positive multiplicity, including when the threshold equals an exponent. -/
theorem profileCut_le {k : ℕ} (lam : Fin k → ℝ) (m : Fin k → ℕ) {F : ℝ → ℝ}
    (h0 : F 0 = ∑ j : Fin k with 0 < lam j, lam j * m j)
    (h : ∀ n : ℕ, F ((n : ℝ) + 1)⁻¹ = ∑ j : Fin k with ((n : ℝ) + 1)⁻¹ < lam j,
      (lam j - ((n : ℝ) + 1)⁻¹) * m j)
    {i : Fin k} (hi : 0 < lam i) (hm : 0 < m i) :
    ((profileCut F : ℝ) + 1)⁻¹ ≤ lam i := by
  have hdrop (n : ℕ) : F 0 - F ((n : ℝ) + 1)⁻¹ =
      ∑ j : Fin k with 0 < lam j, min ((n : ℝ) + 1)⁻¹ (lam j) * m j := by
    simp only [h0, h n, Finset.sum_filter]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : 0 < lam j
    · by_cases hs : ((n : ℝ) + 1)⁻¹ < lam j
      · simp only [ite_eq_left hj, ite_eq_left hs, min_eq_left hs.le, ← sub_mul, sub_sub_cancel]
      · simp only [ite_eq_left hj, ite_eq_right hs, min_eq_right (not_lt.mp hs), sub_zero]
    · have hs : ¬ ((n : ℝ) + 1)⁻¹ < lam j :=
        not_lt.mpr ((not_lt.mp hj).trans (by positivity))
      simp only [ite_eq_right hj, ite_eq_right hs, sub_self]
  have he (n : ℕ) : rankAt F n ↔
      ∀ j ∈ Finset.univ.filter (fun j => 0 < lam j),
        min ((n : ℝ) + 1)⁻¹ (lam j) * m j = ((n : ℝ) + 1)⁻¹ * m j := by
    rw [rankAt, hdrop, profileRank_eq lam m h0 h, Nat.cast_sum,
      ← eq_inv_mul_iff_mul_eq₀ (show (n : ℝ) + 1 ≠ 0 by positivity), Finset.mul_sum]
    exact Finset.sum_eq_sum_iff_of_le fun _ _ =>
      mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
  have ht : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hs (j : Fin k) : ∀ᶠ n : ℕ in atTop, 0 < lam j → ((n : ℝ) + 1)⁻¹ < lam j := by
    by_cases hj : 0 < lam j
    · filter_upwards [ht.eventually (gt_mem_nhds hj)] with n hn using fun _ => hn
    · exact .of_forall fun _ hj' => (hj hj').elim
  have hex : ∃ n, rankAt F n := by
    obtain ⟨n, hn⟩ := (eventually_all.mpr hs).exists
    refine ⟨n, (he n).mpr fun j hj => ?_⟩
    rw [min_eq_left (hn j (Finset.mem_filter.mp hj).2).le]
  have hc : rankAt F (profileCut F) :=
    (Nat.find_spec (exists_cut F)).resolve_right (not_not.mpr hex)
  have hi' := (he _).mp hc i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
  exact min_eq_left_iff.mp (mul_right_cancel₀ (show (m i : ℝ) ≠ 0 by positivity) hi')

end LedrappierYoung
