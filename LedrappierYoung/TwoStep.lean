import LedrappierYoung.FastFlag

/-!
# A local two-step criterion for a fast flag

If a pair misses a cutoff in one backward step, a strictly larger lower
bound holds at the next step as long as the pair remains local. Iteration
then excludes such a miss for any orbit in the corresponding tube. At the
last level the larger lower bound exceeds one, so boundedness suffices.
-/

open MeasureTheory Filter Metric InvariantGraphs SmoothDynamics.Subordinate
open scoped Topology

namespace LedrappierYoung.Fast

/-- A violation of the one-step bound propagates and grows too fast
for the prescribed envelope, regardless of its constant. -/
theorem geometric_bound {d : ℕ → ℝ} {ρ σ β C : ℝ} (hρ : 0 ≤ ρ)
    (hσ : ρ < σ) (hβ : 0 ≤ β) (hgap : β < σ)
    (hd : ∀ n, 0 ≤ d n) (hb : ∀ n, d n ≤ C * β ^ n)
    (hu : ∀ n, ρ * d n < d (n+1) → σ * d (n+1) ≤ d (n+2)) :
    ∀ n, d n ≤ d 0 * ρ ^ n := by
  have step (n : ℕ) : d (n+1) ≤ ρ * d n := by
    by_contra! h
    have hp := (mul_nonneg hρ (hd n)).trans_lt h
    have hs := hρ.trans_lt hσ
    have hprop (m : ℕ) :
        ρ * d (n+m) < d (n+m+1) ∧ σ ^ m * d (n+1) ≤ d (n+m+1) := by
      induction m with
      | zero => simpa using h
      | succ m ih =>
        have hsm := hu _ ih.1
        have hpos := (mul_nonneg hρ (hd (n+m))).trans_lt ih.1
        refine ⟨(mul_lt_mul_of_pos_right hσ hpos).trans_le hsm, ?_⟩
        rw [pow_succ', mul_assoc]
        exact (mul_le_mul_of_nonneg_left ih.2 hs.le).trans hsm
    have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hβ hs.le)
      ((div_lt_one hs).mpr hgap)).const_mul (C * β ^ (n+1))
    rw [mul_zero] at hlim
    apply hp.not_ge
    apply ge_of_tendsto' hlim
    intro m
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hs m), mul_comm (d _),
      mul_assoc C, ← pow_add, show n+1+m = n+m+1 by omega]
    exact (hprop m).2.trans (hb _)
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    apply (step n).trans
    rw [pow_succ, ← mul_assoc, mul_comm (d 0 * ρ ^ n)]
    exact mul_le_mul_of_nonneg_left ih hρ

variable {X : Type} [MetricSpace X] {T : X ≃ X} {R ρ σ D : ℝ} {x y : X}

/-- This test involves just a pair and its first two inverse images. -/
def TwoStep (T : X ≃ X) (R ρ σ : ℝ) : Prop :=
  ∀ x y, dist x y ≤ R → dist (T.symm x) (T.symm y) ≤ R →
    ρ * dist x y < dist (T.symm x) (T.symm y) →
    σ * dist (T.symm x) (T.symm y) ≤ dist (T.symm (T.symm x)) (T.symm (T.symm y))

theorem TwoStep.contracts (h : TwoStep T R ρ σ) (hr : 0 ≤ ρ) (hs : ρ < σ)
    {β : ℝ} (hb : 0 ≤ β) (hb' : β < σ) (hb1 : β ≤ 1)
    (hd : 0 ≤ D) (hR : D ≤ R) (ht : Tube T β D x y) : y ∈ contracting T ρ x := by
  have hloc (n : ℕ) := (ht n).trans
    ((mul_le_of_le_one_right hd (pow_le_one₀ hb hb1)).trans hR)
  refine geometric_bound (d := fun n => dist (T.symm^[n] x) (T.symm^[n] y)) hr hs hb hb'
    (fun _ => dist_nonneg) ht ?_
  intro n
  simpa only [Function.iterate_succ_apply'] using h _ _ (hloc n)
    (by simpa only [Function.iterate_succ_apply'] using hloc (n+1))

theorem TwoStep.gap (h : TwoStep T R ρ σ) (hr : 0 < ρ) (hr1 : ρ ≤ 1)
    (hs : ρ < σ) (hd : 0 < D) (hR : 2 * D / ρ ≤ R) : Gap T D ρ D := by
  intro x y he ht n
  exact (h.contracts hr.le hs hr.le hs hr1 (by positivity) hR ht n).trans
    (mul_le_mul_of_nonneg_right he (pow_pos hr _).le)

theorem TwoStep.full (h : TwoStep T R ρ σ) (hr : 0 < ρ) (hr1 : ρ ≤ 1)
    (hs : 1 < σ) (hd : 0 < D) (hR : D ≤ R)
    (ht : ∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] y) < D) : Tube T ρ D x y := by
  have ht' : Tube T 1 D x y := fun n => by simpa using (ht n).le
  exact fun n => (h.contracts hr.le (hr1.trans_lt hs) zero_le_one hs le_rfl hd.le hR ht' n).trans
    (mul_le_mul_of_nonneg_right (ht 0).le (pow_pos hr _).le)

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]

/-- A local criterion for building the entire tower. Each label is
subordinate to the associated contracting plaque in the ordinary metric,
as well as to the weighted backward metric. The mesh can be arbitrarily small. -/
theorem exists_tower_of_twoStep (ht : MeasurePreserving T μ μ) (hi : Continuous T.symm)
    {q : ℕ} {r s : ℕ → ℝ} (hq : 1 ≤ q) (hp : ∀ i, 1 ≤ i → i ≤ q → 0 < r i)
    (ho : ∀ i j, 1 ≤ i → i ≤ j → j ≤ q → r i ≤ r j)
    (hl : r q < 1) (hg : ∀ i, 1 ≤ i → i ≤ q → r i < s i)
    (hu : ∀ i, 1 ≤ i → i ≤ q → TwoStep T R (r i) (s i))
    (hd : 0 < D) (hR : 2 * D / r 1 ≤ R) :
    ∃ k : ℕ, ∃ a : X → Fin k → Bool, ∃ L : ℕ → Label X, Tower μ T D D r q a L ∧
      ∀ i, 1 ≤ i → i ≤ q → LocallySubordinate μ T D (r i) (L i).l := by
  have h1 := hp 1 le_rfl hq
  have hl' (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ q) := (ho i q hi hi' le_rfl).trans hl.le
  have hsize : D ≤ R := by
    apply le_trans _ hR
    exact (le_div_iff₀ h1).mpr
      ((mul_le_of_le_one_right hd.le (hl' 1 le_rfl hq)).trans (by linarith))
  have sc : Scales T D D r q := by
    refine ⟨hq, hd, le_rfl, hp, ho, hl, ?_⟩
    intro i hi hi'
    exact (hu i hi hi').gap (hp i hi hi') (hl' i hi hi') (hg i hi hi') hd
      ((div_le_div_of_nonneg_left (by positivity) h1 (ho 1 i le_rfl hi hi')).trans hR)
  obtain ⟨k, a, L, H⟩ := exists_tower ht hi sc
  refine ⟨k, a, L, H, fun i hi hi' => ?_⟩
  filter_upwards [H.subordinate i hi hi'] with x hx
  obtain ⟨δ, hδ, hin, hout⟩ := hx
  have hr := (hp i hi hi').le
  refine ⟨δ, hδ, ?_, ?_⟩
  · rintro y ⟨hy, hb⟩
    have hxy : dist x y < δ := by rw [dist_comm]; exact mem_ball.mp hb
    exact (hin y fun n => (hy n).trans
      (mul_le_mul_of_nonneg_right hxy.le (pow_nonneg hr n))).symm
  · intro y hy
    have hpast := ((H.codes i hi hi' y x).mp hy).1
    exact ⟨(hu i hi hi').contracts hr (hg i hi hi') hr (hg i hi hi') (hl' i hi hi')
      hd.le hsize (hout y (Eq.symm hy)).1, H.fine y x (congrFun hpast 0)⟩

end LedrappierYoung.Fast
