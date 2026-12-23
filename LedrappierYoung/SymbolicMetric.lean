import LedrappierYoung.Formula

/-!
# A metric criterion using individual symbol disagreements

For points with the same past a discrepancy in factor i at time t carries
weight wᵢ(t). The weights may depend on the centre and only their logarithmic
rates are prescribed. The distance is comparable with the largest weight
of a discrepancy. This criterion gives the required mixed-word inclusions
simultaneously at all cuts.
-/

open MeasureTheory Filter Set Metric SmoothDynamics.Subordinate
open SmoothDynamics.GrowthTransport SmoothDynamics.TwoSpeed
open InvariantGraphs.ProductGeometry

namespace LedrappierYoung.Flag

variable {I X : Type} [MeasurableSpace X] [MeasurableSpace I] [Fintype I]
  [StandardBorelSpace I] (F : Flag I) {T : X ≃ X} {p : X → I}

/-- Unpack the recursive mixed word as a family of symbol equalities. -/
theorem mem_cell_iff (ht : Measurable T) (hp : Measurable p)
    (m n : ℕ) (x y : X) :
    y ∈ (F.mixed ht hp m n).cell x ↔
    ∀ i, i ≤ m → ∀ t : ℕ, t < F.horizon i n →
      F.symbol i (p (T^[t+1] y)) = F.symbol i (p (T^[t+1] x)) := by
  induction m with
  | zero =>
    rw [mixed]
    constructor
    · intro h i hi t ht'
      obtain rfl := Nat.eq_zero_of_le_zero hi
      rw [horizon_zero] at ht'
      exact congrFun h ⟨t, ht'⟩
    · intro h
      funext j
      exact h 0 le_rfl j.val (by rw [horizon_zero]; exact j.isLt)
  | succ m ih =>
    rw [mixed, Block.pair_cell, mem_inter_iff, ih]
    constructor
    · rintro ⟨ha, hb⟩ i hi t hj
      rcases Nat.eq_or_lt_of_le hi with rfl | hlt
      · exact congrFun hb ⟨t, hj⟩
      · exact ha i (Nat.le_of_lt_succ hlt) t hj
    · intro h
      exact ⟨fun i hi => h i (Nat.le_succ_of_le hi), funext fun j =>
        h (m+1) le_rfl j.val j.isLt⟩

variable [MetricSpace X]

/-- Compare distances on a past atom with single-symbol disagreement
weights. A constant prefactor in the weights has no effect on their rates.
The two bounds can use different weights. -/
def SymbolicMetric (T : X ≃ X) (p : X → I) (m : ℕ) (x : X) : Prop :=
  ∃ u v : ℕ → ℕ → ℝ,
    (∀ i, i ≤ m → Antitone (u i) ∧ Antitone (v i) ∧
      HasRate (u i) (-F.χ i) ∧ HasRate (v i) (-F.χ i)) ∧
    ∀ y, past T p y = past T p x → y ≠ x →
      (∀ i, i ≤ m → ∀ t : ℕ, F.symbol i (p (T^[t+1] y)) ≠ F.symbol i (p (T^[t+1] x)) →
        u i t ≤ dist y x) ∧
      ∃ i, i ≤ m ∧ ∃ t : ℕ, F.symbol i (p (T^[t+1] y)) ≠ F.symbol i (p (T^[t+1] x)) ∧
        dist y x ≤ v i t

omit [MeasurableSpace X] [MeasurableSpace I] [Fintype I] [StandardBorelSpace I] [MetricSpace X] in
private theorem envelope (u v : ℕ → ℕ → ℝ) (m : ℕ)
    (hw : ∀ i, i ≤ m → HasRate (u i) (-F.χ i) ∧ HasRate (v i) (-F.χ i)) :
    ∃ r s : ℕ → ℝ, HasRate r (-F.χ 0) ∧ HasRate s (-F.χ 0) ∧
      ∀ i, i ≤ m → ∀ n, r n ≤ u i (F.horizon i n) ∧ v i (F.horizon i n) ≤ s n := by
  have aux (i : ℕ) (f : ℕ → ℝ) (hf : HasRate f (-F.χ i)) :
      HasRate (fun n => f (F.horizon i n)) (-F.χ 0) := by
    simpa only [mul_neg, div_mul_cancel₀ _ (F.positive i).ne'] using
      rate_subseq hf (F.horizon_limit i) (F.time_fraction i)
  induction m with
  | zero =>
    refine ⟨_, _, aux 0 _ (hw 0 le_rfl).1, aux 0 _ (hw 0 le_rfl).2, ?_⟩
    intro i hi n
    obtain rfl := Nat.eq_zero_of_le_zero hi
    exact ⟨le_rfl, le_rfl⟩
  | succ m ih =>
    obtain ⟨r, s, hr, hs, hb⟩ := ih fun i hi => hw i (Nat.le_succ_of_le hi)
    refine ⟨_, _, rate_min hr (aux _ _ (hw _ le_rfl).1),
      rate_max hs (aux _ _ (hw _ le_rfl).2), ?_⟩
    intro i hi n
    rcases Nat.eq_or_lt_of_le hi with rfl | hlt
    · exact ⟨min_le_right _ _, le_max_right _ _⟩
    · obtain ⟨h₁, h₂⟩ := hb i (Nat.le_of_lt_succ hlt) n
      exact ⟨(min_le_left _ _).trans h₁, h₂.trans (le_max_left _ _)⟩

/-- A sufficient condition for the sole geometric hypothesis in `Flag.formula`. -/
theorem fits_of_symbolic_metric (ht : Measurable T) (hp : Measurable p)
    {m : ℕ} {x : X} (hx : F.SymbolicMetric T p m x) :
    Fits (past T p) x (fun n => (F.mixed ht hp m n).cell x) (F.χ 0) := by
  obtain ⟨u, v, hw, hd⟩ := hx
  obtain ⟨r, s, hr, hs, hb⟩ := F.envelope u v m (fun i hi => (hw i hi).2.2)
  have hs' := (hasRate_const (zero_lt_two : (0 : ℝ) < 2)).mul hs
  rw [zero_add] at hs'
  refine ⟨_, _, rate_min hr hs, hs', ?_⟩
  filter_upwards [hs.1] with n hn
  refine ⟨(min_le_right _ _).trans (by linarith), ?_, ?_⟩
  · rintro y ⟨hy, he⟩
    apply (F.mem_cell_iff ht hp m n x y).mpr
    intro i hi t hti
    by_contra h
    have hne : y ≠ x := fun e => h (by rw [e])
    have h₁ := (hd y he hne).1 i hi t h
    have h₂ := (hw i hi).1 hti.le
    exact (mem_ball.mp hy).not_ge
      ((min_le_left _ _).trans ((hb i hi n).1.trans (h₂.trans h₁)))
  · rintro y ⟨hy, he⟩
    apply mem_ball.mpr
    by_cases h : y = x
    · rw [h, dist_self]; positivity
    obtain ⟨i, hi, t, ht', hle⟩ := (hd y he h).2
    have hti : F.horizon i n ≤ t :=
      le_of_not_gt fun hlt => ht' ((F.mem_cell_iff ht hp m n x y).mp hy i hi t hlt)
    exact (hle.trans (((hw i hi).2.1 hti).trans (hb i hi n).2)).trans_lt (by linarith)

open ErgodicTheory.Entropy InvariantGraphs.LedrappierYoung
open SmoothDynamics.ConditionalPlaques

/-- Entropy, all partial dimensions and the nonnegative increments for the
weighted symbolic metric. The detailed entropy statements are in `Flag.formula`. -/
theorem symbolic_formula [StandardBorelSpace X] [BorelSpace X] [SecondCountableTopology X]
    {μ : Measure X} [IsProbabilityMeasure μ] (ht : Ergodic T μ)
    (hp : Measurable p) (m : ℕ) (hlast : F.symbol m = id)
    (hg : ∀ᵐ x ∂μ, F.SymbolicMetric T p m x) :
    ∃ γ : ℕ → ℝ, (∀ i, i ≤ m → 0 ≤ γ i) ∧
      ksEntropy μ T = ((∑ i ∈ Finset.range (m+1), F.χ i * γ i : ℝ) : EReal) ∧
      ∀ᵐ x ∂μ,
        Exact (law μ (past T p) x) (∑ j ∈ Finset.range (m+1), γ j) ∧
        ∀ i, i ≤ m → Exact (law μ (fast T p (F.symbol i)) x)
          ((∑ j ∈ Finset.range (m+1), γ j) - ∑ j ∈ Finset.range (i+1), γ j) := by
  have hi := InvariantGraphs.GeometricBound.inverse_measurable ht.measurable
  obtain ⟨_, _, _, _, _, hn, _, hstep, hsum, hex⟩ :=
    F.formula ht hi hp m hlast (hg.mono fun _ hx => F.fits_of_symbolic_metric ht.measurable hp hx)
  let D := F.dimension ht.measurable hp μ
  let γ : ℕ → ℝ
    | 0 => D 0
    | i+1 => D (i+1) - D i
  have htel (k : ℕ) : (∑ i ∈ Finset.range (k+1), γ i) = D k := by
    induction k with
    | zero => simp [γ]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      change D k + (D (k+1) - D k) = _
      ring
  refine ⟨γ, ?_, ?_, ?_⟩
  · rintro (_ | i) hi'
    · simpa only [sub_sub_cancel] using hn
    · change 0 ≤ D (i+1) - D i
      have h : 0 ≤ D m - D i - (D m - D (i+1)) := (hstep i hi').2.1
      linarith
  · rw [hsum, Finset.sum_range_succ', add_comm]
    apply congrArg (fun z : ℝ => (z : EReal))
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      change F.χ (i+1) * (D m - D i - (D m - D (i+1))) =
        F.χ (i+1) * (D (i+1) - D i)
      ring
    · change F.χ 0 * (D m - (D m - D 0)) = F.χ 0 * D 0
      rw [sub_sub_cancel]
  · simp_rw [htel]
    exact hex

end LedrappierYoung.Flag
