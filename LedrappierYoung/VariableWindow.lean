import LedrappierYoung.Slack
import Mathlib.Data.Nat.Dist

/-!
# Exponential decay from windows of variable length

The comparison index may depend on the sequence as well as the time.
An estimate with an exponential factor in the length of the jump needs
no uniform bound on that length.
-/

namespace LedrappierYoung

variable {d : ℕ → ℝ} {a C : ℝ} {N : ℕ}

/-- A comparison step of length `k` may reduce the depth by at most `k`.
The quantitative bound is needed only at the boundary. Boundedness of
the whole sequence rules out an infinite chain of increasing violations. -/
theorem variable_window_depth_bdd {h : ℕ → ℕ} (ha : 0 < a) (hc : 0 < C)
    (h_bdd : BddAbove (Set.range d)) (h_init : ∀ i, h i < N → d i ≤ C)
    (hw : ∀ i, N ≤ h i → ∃ j k : ℕ, 0 < k ∧ h i ≤ h j + k ∧
      d i ≤ scale (-a) k * d j) :
    ∀ i, d i ≤ (C * scale a N) * scale (-a) (h i) := by
  let B (i : ℕ) := (C * scale a N) * scale (-a) (h i)
  have hp (i : ℕ) : 0 < B i := mul_pos (mul_pos hc (scale_pos _ _)) (scale_pos _ _)
  have inner (i : ℕ) (hi : B i < d i) : N ≤ h i := by
    by_contra! hsmall
    apply hi.not_ge
    refine (h_init i hsmall).trans ?_
    unfold B scale
    rw [mul_assoc, ← Real.exp_add, mul_neg, ← sub_eq_add_neg, ← sub_mul]
    exact le_mul_of_one_le_right hc.le (Real.one_le_exp_iff.mpr
      (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hsmall.le)) ha.le))
  have compare (i j k : ℕ) (hij : h i ≤ h j + k) : scale (-a) k * B j ≤ B i := by
    have hs : scale (-a) (h j) * scale (-a) k ≤ scale (-a) (h i) := by
      rw [scale, scale, scale, ← Real.exp_add, ← add_mul, ← Nat.cast_add]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right
        (Nat.cast_le.mpr hij) (neg_nonpos.mpr ha.le))
    unfold B
    rw [mul_comm (scale (-a) k), mul_assoc]
    exact mul_le_mul_of_nonneg_left hs (mul_pos hc (scale_pos _ _)).le
  intro i
  by_contra! hi
  let S := {v : ℝ | ∃ j, B j < d j ∧ d j = v}
  have hiS : d i ∈ S := ⟨i, hi, rfl⟩
  have hb : BddAbove S := h_bdd.mono (by
    rintro _ ⟨j, _, rfl⟩
    exact ⟨j, rfl⟩)
  have hs : 0 < sSup S := ((hp i).trans hi).trans_le (le_csSup hb hiS)
  -- A violation would propagate to another violation larger by at least exp(a).
  apply (mul_lt_of_lt_one_left hs (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))).not_ge
  refine csSup_le ⟨_, hiS⟩ ?_
  rintro _ ⟨j, hj, rfl⟩
  obtain ⟨l, k, hk, hstep, hbound⟩ := hw j (inner j hj)
  have hl : B l < d l := by
    apply lt_of_not_ge
    exact fun hle => hj.not_ge (hbound.trans
      ((mul_le_mul_of_nonneg_left hle (scale_pos _ _).le).trans (compare j l k hstep)))
  have ht : scale (-a) k ≤ Real.exp (-a) := by
    apply Real.exp_le_exp.mpr
    simpa using mul_le_mul_of_nonpos_right
      (show (1 : ℝ) ≤ k by exact_mod_cast hk) (neg_nonpos.mpr ha.le)
  exact hbound.trans (mul_le_mul ht (le_csSup hb (show d l ∈ S from ⟨l, hl, rfl⟩))
    ((hp l).trans hl).le (Real.exp_pos _).le)

/-- The depth bound when the boundary constant bounds the entire sequence. -/
theorem variable_window_depth {h : ℕ → ℕ} (ha : 0 < a) (hc : 0 < C)
    (hd : ∀ i, d i ≤ C)
    (hw : ∀ i, N ≤ h i → ∃ j k : ℕ, 0 < k ∧ h i ≤ h j + k ∧
      d i ≤ scale (-a) k * d j) :
    ∀ i, d i ≤ (C * scale a N) * scale (-a) (h i) :=
  variable_window_depth_bdd ha hc ⟨C, Set.forall_mem_range.mpr hd⟩ (fun i _ => hd i) hw

/-- A bounded one-sided sequence decays at the comparison rate. The
witness may be on either side of the centre at any positive distance. -/
theorem variable_window_decay (ha : 0 < a) (hc : 0 < C) (hd : ∀ i, d i ≤ C)
    (hw : ∀ i : ℕ, N ≤ i → ∃ j : ℕ, j ≠ i ∧ d i ≤ scale (-a) (Nat.dist i j) * d j) :
    ∀ i : ℕ, d i ≤ (C * scale a N) * scale (-a) i := by
  refine variable_window_depth (h := id) ha hc hd ?_
  intro i hi
  obtain ⟨j, hj, hij⟩ := hw i hi
  exact ⟨j, Nat.dist i j, Nat.dist_pos_of_ne hj.symm, Nat.dist_tri_right' i j, hij⟩

/-- For a bounded sequence the first `N` terms alone determine the
prefactor in the decay estimate for symmetric windows. -/
theorem variable_window_decay_bdd_endpoints (ha : 0 < a) (hc : 0 < C)
    (h_bdd : BddAbove (Set.range d)) (h_init : ∀ i < N, d i ≤ C)
    (hw : ∀ i : ℕ, N ≤ i → ∃ k : ℕ, 0 < k ∧ k ≤ i ∧
      d i ≤ scale (-a) k * max (d (i - k)) (d (i + k))) :
    ∀ i : ℕ, d i ≤ (C * scale a N) * scale (-a) i := by
  refine variable_window_depth_bdd (h := id) ha hc h_bdd h_init ?_
  intro i hi
  obtain ⟨k, hk, hki, hbound⟩ := hw i hi
  rcases max_choice (d (i - k)) (d (i + k)) with he | he <;> rw [he] at hbound
  · exact ⟨i - k, k, hk, (Nat.sub_add_cancel hki).ge, hbound⟩
  · exact ⟨i + k, k, hk, show i ≤ i + k + k by omega, hbound⟩

/-- Symmetric windows in the one-sided sequence. Their radii may vary
arbitrarily between one and the time of the centre. -/
theorem variable_window_decay_endpoints (ha : 0 < a) (hc : 0 < C) (hd : ∀ i, d i ≤ C)
    (hw : ∀ i : ℕ, N ≤ i → ∃ k : ℕ, 0 < k ∧ k ≤ i ∧
      d i ≤ scale (-a) k * max (d (i - k)) (d (i + k))) :
    ∀ i : ℕ, d i ≤ (C * scale a N) * scale (-a) i :=
  variable_window_decay_bdd_endpoints ha hc ⟨C, Set.forall_mem_range.mpr hd⟩
    (fun i _ => hd i) hw

/-- On a finite orbit segment the same argument gives exponential
decay in the distance from the nearer endpoint. -/
theorem variable_window_decay_segment {L : ℕ} (hN : 0 < N) (ha : 0 < a) (hc : 0 < C)
    (hd : ∀ i ≤ L, d i ≤ C)
    (hw : ∀ i : ℕ, N ≤ i → i + N ≤ L → ∃ k : ℕ, 0 < k ∧ k ≤ i ∧ i + k ≤ L ∧
      d i ≤ scale (-a) k * max (d (i - k)) (d (i + k))) :
    ∀ i ≤ L, d i ≤ (C * scale a N) * scale (-a) (min i (L - i)) := by
  let h (i : ℕ) := min i (L - i)
  let u (i : ℕ) := d (min i L)
  have hu (i : ℕ) : u i ≤ C := hd _ (min_le_right _ _)
  have he (i : ℕ) (hi : i ≤ L) : u i = d i := by simp [u, hi]
  have hw' (i : ℕ) (hi : N ≤ h i) :
      ∃ j k : ℕ, 0 < k ∧ h i ≤ h j + k ∧ u i ≤ scale (-a) k * u j := by
    unfold h at hi ⊢
    obtain ⟨k, hk, hki, hkl, hbound⟩ := hw i (by omega) (by omega)
    rw [he i (by omega)]
    rcases max_choice (d (i - k)) (d (i + k)) with hm | hm <;> rw [hm] at hbound
    · exact ⟨i - k, k, hk, by omega, by rwa [he _ (by omega)]⟩
    · exact ⟨i + k, k, hk, by omega, by rwa [he _ hkl]⟩
  intro i hi
  rw [← he _ hi]
  exact variable_window_depth ha hc hu hw' i

end LedrappierYoung
