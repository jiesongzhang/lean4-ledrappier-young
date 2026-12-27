import LedrappierYoung.SpectralIntervals

/-!
# Cutoffs for the positive part of a finite spectrum

The positive exponents form an initial segment. When zero occurs,
the last cutoff separates it from the smallest positive exponent.
For a hyperbolic spectrum we can choose the last cutoff below zero.
-/

namespace LedrappierYoung

/-- The index of a spectral block starts at zero, while the corresponding
flag level starts at one. The first cutoff also controls the ambient rate. -/
structure PositiveCuts {k : ℕ} (lam : Fin k → ℝ) (q : ℕ)
    (τ χ f : ℕ → ℝ) (idx : ℕ → Fin k) (L : ℝ) : Prop where
  count : 1 ≤ q
  top : L ≤ τ 0
  indices : ∀ i, i < q → (idx i).val = i
  rates : ∀ i, i < q → χ (i + 1) = lam (idx i)
  positives : ∀ j : Fin k, 0 < lam j ↔ j.val < q
  gap : ∀ i, i < q → max 0 (τ (i + 1)) < χ (i + 1)
  above : ∀ i, i < q → χ (i + 1) < τ i
  margin : ∀ i, i < q → τ i < f i
  faster : ∀ i, i < q → ∀ j < idx i, f i < lam j
  slower : ∀ i, i < q → ∀ j > idx i, lam j < τ (i + 1)

/-- For a hyperbolic spectrum the last cutoff can have negative sign. -/
structure SpectralCuts {k : ℕ} (lam : Fin k → ℝ) (q : ℕ)
    (τ χ f : ℕ → ℝ) (idx : ℕ → Fin k) (L : ℝ) : Prop
    extends PositiveCuts lam q τ χ f idx L where
  last : τ q < 0

namespace PositiveCuts

variable {k q : ℕ} {lam : Fin k → ℝ} {τ χ t : ℕ → ℝ} {idx : ℕ → Fin k} {L : ℝ}

/-- A neutral exponent is the first exponent after the positive levels. -/
theorem zero_index (H : PositiveCuts lam q τ χ t idx L) (hd : StrictAnti lam)
    {i : Fin k} (hi : lam i = 0) : i.val = q := by
  apply le_antisymm
  · by_contra! h
    let j : Fin k := ⟨q, h.trans i.isLt⟩
    have hj : 0 < lam j := hi ▸ hd (show j < i from h)
    exact (lt_irrefl q) ((H.positives j).mp hj)
  · exact le_of_not_gt fun h => (ne_of_gt ((H.positives i).mpr h)) hi

/-- The last cutoff separates the neutral space from all positive spaces. -/
theorem neutral_gap (H : PositiveCuts lam q τ χ t idx L) (hd : StrictAnti lam)
    {i : Fin k} (hi : lam i = 0) : 0 < τ q ∧ ∀ j < i, τ q < lam j := by
  obtain ⟨n, hn⟩ : ∃ n, n + 1 = q := ⟨q - 1, by have := H.count; omega⟩
  have hnq : n < q := hn ▸ Nat.lt_succ_self _
  have hz := H.zero_index hd hi
  have hind := H.indices n hnq
  rw [← hn]
  constructor
  · rw [← hi]
    exact H.slower n hnq i (Fin.lt_def.mpr (by omega))
  · intro j hj
    have hj' := Fin.lt_def.mp hj
    have hgap := (max_lt_iff.mp (H.gap n hnq)).2
    rw [H.rates n hnq] at hgap
    exact hgap.trans_le (hd.antitone (Fin.le_def.mpr (by omega)))

end PositiveCuts

private theorem choose_positive_cuts {k : ℕ} {lam : Fin k → ℝ} (h : StrictAnti lam)
    (hp : ∃ i, 0 < lam i) (L : ℝ) :
    ∃ q τ χ f idx, PositiveCuts lam q τ χ f idx L ∧ ((∀ i, lam i ≠ 0) → τ q < 0) := by
  classical
  let s := Finset.univ.filter fun j => 0 < lam j
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := hp
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let a := s.max' hs
  let q := a.val + 1
  have hpos (j : Fin k) : 0 < lam j ↔ j.val < q := by
    change 0 < lam j ↔ j.val < a.val + 1
    rw [Nat.lt_succ_iff, ← Fin.le_def]
    refine ⟨fun hj => s.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩), ?_⟩
    exact fun hj => lt_of_lt_of_le (Finset.mem_filter.mp (s.max'_mem hs)).2 (h.antitone hj)
  let idx (i : ℕ) : Fin k := if hi : i < k then ⟨i, hi⟩ else a
  have hidx (i : ℕ) (hi : i < q) : (idx i).val = i := by
    simp only [idx, dite_eq_left (hi.trans_le (Nat.succ_le_of_lt a.isLt))]
  have hχ (i : ℕ) (hi : i < q) : 0 < lam (idx i) :=
    (hpos _).mpr (by rwa [hidx i hi])
  let cap (i : ℕ) := if i = a.val ∧ (∀ j, lam j ≠ 0) then 0 else lam (idx i)
  have hcap (i : ℕ) (j : Fin k) (hj : j > idx i) : lam j < cap i := by
    unfold cap
    split
    · rename_i hlast
      obtain ⟨hi, hn⟩ := hlast
      subst i
      have hj' := Fin.lt_def.mp hj
      rw [hidx a.val (Nat.lt_succ_self _)] at hj'
      exact lt_of_le_of_ne (le_of_not_gt fun h' =>
        (Nat.not_lt_of_ge (Nat.succ_le_of_lt hj')) ((hpos j).mp h')) (hn j)
    · exact h hj
  choose b ξ ν _ hband hlow hhigh using fun i => slower_interval (hcap i)
  let τ : ℕ → ℝ
    | 0 => max L (lam (idx 0) + 1)
    | i + 1 => ν i
  have hslow (i : ℕ) (j : Fin k) (hj : j > idx i) : lam j < τ (i + 1) := by
    change lam j < ν i
    linarith only [hlow i, (hband i j (Finset.mem_Ioi.mpr hj)).2]
  have hgap (i : ℕ) (hi : i < q) : max 0 (τ (i + 1)) < lam (idx i) := by
    refine max_lt (hχ i hi) ((hhigh i).trans_le ?_)
    unfold cap
    split
    · exact (hχ i hi).le
    · exact le_rfl
  have hprev (i : ℕ) (hi : i < q) (j : Fin k) (hj : j < idx i) : τ i < lam j := by
    have hj' := Fin.lt_def.mp hj
    rw [hidx i hi] at hj'
    cases i with
    | zero => exact (Nat.not_lt_zero _ hj').elim
    | succ i =>
      have hi' := Nat.lt_of_succ_lt hi
      refine (max_lt_iff.mp (hgap i hi')).2.trans_le (h.antitone ?_)
      rw [Fin.le_def, hidx i hi']
      exact Nat.le_of_lt_succ hj'
  have hfast (i : ℕ) : ∃ f : ℝ, i < q → τ i < f ∧ ∀ j < idx i, f < lam j := by
    by_cases hi : i < q
    · obtain ⟨c, σ, l, _, hc, hl, ht⟩ := faster_interval (hprev i hi)
      exact ⟨l, fun _ => ⟨ht, fun j hj => by
        linarith only [hl, (hc j (Finset.mem_Iio.mpr hj)).1]⟩⟩
    · exact ⟨0, fun h' => (hi h').elim⟩
  choose f hf using hfast
  refine ⟨q, τ, fun n => lam (idx (n - 1)), f, idx, ⟨Nat.succ_pos _, le_max_left _ _, hidx,
    fun _ _ => rfl, hpos, hgap, ?_, fun i hi => (hf i hi).1, fun i hi => (hf i hi).2,
    fun i _ => hslow i⟩, ?_⟩
  · intro i hi
    change lam (idx i) < τ i
    cases i with
    | zero => exact (lt_add_one _).trans_le (le_max_right _ _)
    | succ i =>
      apply hslow
      apply Fin.lt_def.mpr
      rw [hidx i (Nat.lt_of_succ_lt hi), hidx _ hi]
      exact Nat.lt_succ_self _
  · intro hn
    change ν a.val < 0
    simpa only [cap, ite_eq_left (show a.val = a.val ∧ ∀ j, lam j ≠ 0 from ⟨rfl, hn⟩)]
      using hhigh a.val

/-- Choose cutoffs around every positive exponent, allowing a neutral space. -/
theorem positive_cuts {k : ℕ} {lam : Fin k → ℝ} (h : StrictAnti lam)
    (hp : ∃ i, 0 < lam i) (L : ℝ) :
    ∃ q τ χ f idx, PositiveCuts lam q τ χ f idx L := by
  obtain ⟨q, τ, χ, f, idx, H, _⟩ := choose_positive_cuts h hp L
  exact ⟨q, τ, χ, f, idx, H⟩

/-- Choose all cutoff rates, including when either outer band is empty. -/
theorem spectral_cuts {k : ℕ} {lam : Fin k → ℝ} (h : StrictAnti lam)
    (hp : ∃ i, 0 < lam i) (hn : ∀ i, lam i ≠ 0) (L : ℝ) :
    ∃ q τ χ f idx, SpectralCuts lam q τ χ f idx L := by
  obtain ⟨q, τ, χ, f, idx, H, hlast⟩ := choose_positive_cuts h hp L
  exact ⟨q, τ, χ, f, idx, H, hlast hn⟩

end LedrappierYoung
