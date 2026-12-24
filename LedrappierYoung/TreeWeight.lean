import LedrappierYoung.Blocks

/-!
# A bound on total weight for finite codes

At each step the past symbols and the current auxiliary symbol determine
the row of weights used for the next symbol. Each row and the auxiliary
weights have total mass at most one.
-/

namespace LedrappierYoung

/-- A Kraft bound for a finite set of distinct words with auxiliary symbols.
The row index need not be finite. Only rows used on the given set of words
have to be determined by their past and the current auxiliary symbol. -/
theorem tree_weight {X I J K : Type} [Fintype I] [Fintype J] {n : ℕ}
    (t : Finset X) (p : ℕ → X → I) (e : ℕ → X → J) (r : ℕ → X → K)
    (w : K → I → ℝ) (v : J → ℝ)
    (hw : ∀ k i, 0 ≤ w k i) (hs : ∀ k, ∑ i, w k i ≤ 1)
    (hv : ∀ i, 0 ≤ v i) (hvs : ∑ i, v i ≤ 1)
    (hdet : ∀ j < n, ∀ x ∈ t, ∀ y ∈ t, (∀ k < j, p k x = p k y) →
      e j x = e j y → r j x = r j y)
    (hinj : ∀ x ∈ t, ∀ y ∈ t, (∀ j < n, p j x = p j y) → x = y) :
    ∑ x ∈ t, ((∏ j ∈ Finset.range n, w (r j x) (p j x)) *
      ∏ j ∈ Finset.range n, v (e j x)) ≤ 1 := by
  classical
  induction n generalizing t p e r with
  | zero =>
    have hc : t.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy =>
      hinj x hx y hy fun _ h => (Nat.not_lt_zero _ h).elim
    simp only [Finset.range_zero, Finset.prod_empty, Finset.sum_const,
      nsmul_eq_mul, mul_one]
    exact_mod_cast hc
  | succ n ih =>
    let W (x : X) := (∏ j ∈ Finset.range (n + 1), w (r j x) (p j x)) *
      ∏ j ∈ Finset.range (n + 1), v (e j x)
    rw [← Finset.sum_fiberwise t (e 0)]
    refine (Finset.sum_le_sum ?_).trans hvs
    intro a _
    let s := t.filter fun x => e 0 x = a
    change ∑ x ∈ s, W x ≤ v a
    obtain h | ⟨z, hz⟩ := s.eq_empty_or_nonempty
    · rw [h, Finset.sum_empty]
      exact hv a
    obtain ⟨hzt, hza⟩ := Finset.mem_filter.mp hz
    rw [← Finset.sum_fiberwise s (p 0)]
    refine le_trans ?_ (mul_le_of_le_one_left (hv a) (hs (r 0 z)))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    let u := s.filter fun x => p 0 x = i
    have hm {x} (hx : x ∈ u) : x ∈ t ∧ e 0 x = a ∧ p 0 x = i := by
      simpa only [u, s, Finset.mem_filter, and_assoc] using hx
    have head_eq {x y} (hx : x ∈ u) (hy : y ∈ u) {j : ℕ}
        (h : ∀ k < j, p (k + 1) x = p (k + 1) y) :
        ∀ k < j + 1, p k x = p k y := by
      rintro (_ | k) hk
      · exact (hm hx).2.2.trans (hm hy).2.2.symm
      · exact h k (Nat.lt_of_succ_lt_succ hk)
    have htail := ih u (fun k => p (k + 1)) (fun k => e (k + 1)) (fun k => r (k + 1))
      (fun j hj x hx y hy h => hdet (j + 1) (Nat.succ_lt_succ hj)
        x (hm hx).1 y (hm hy).1 (head_eq hx hy h))
      (fun x hx y hy h => hinj x (hm hx).1 y (hm hy).1 (head_eq hx hy h))
    refine le_trans ?_ (mul_le_of_le_one_left (mul_nonneg (hw (r 0 z) i) (hv a)) htail)
    rw [Finset.sum_mul]
    refine le_of_eq (Finset.sum_congr rfl fun x hx => ?_)
    obtain ⟨hxt, hxa, hxi⟩ := hm hx
    have hr := hdet 0 (Nat.zero_lt_succ _) x hxt z hzt
      (fun _ h => (Nat.not_lt_zero _ h).elim) (hxa.trans hza.symm)
    unfold W
    rw [Finset.prod_range_succ', Finset.prod_range_succ', mul_mul_mul_comm, hr, hxi, hxa]

end LedrappierYoung
