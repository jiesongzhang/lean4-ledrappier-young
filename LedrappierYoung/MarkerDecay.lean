import LedrappierYoung.TubeWindows
import LedrappierYoung.VariableWindow
import LedrappierYoung.TrackingDelay
import LedrappierYoung.ReturnEnvelope

/-!
# Patching finite windows at past visits

The marker at time `m` provides a reference trajectory. The resolution
at time `m+1` pays for the length of the subsequent gap, making both
trajectories shadow the reference up to the far endpoint. A midpoint
estimate can therefore be used at every sufficiently large time, even
when gaps between markers are unbounded.
-/

open Filter MeasureTheory Metric Set SmoothDynamics.Subordinate
open scoped NNReal

namespace LedrappierYoung.Recurrent

/-- The gap length `g` only has to pay for a window of radius
`N + 1 + g`. The initial fixed length is absorbed into the mesh. -/
theorem marker_budget {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (N : ℕ) (L : ℝ≥0) :
    ∃ ε D : ℝ, 0 < ε ∧ 0 < D ∧ ε ≤ r/2 ∧
      ∀ g i : ℕ, i + 1 ≤ 2 * (N + 1 + g) →
        (L : ℝ)^i * (ε * scale (-D) g) ≤ (r/2) * scale (-t) (i+1) := by
  let D := 2 * ((L : ℝ) + t)
  have hD : 0 < D := by unfold D; positivity
  refine ⟨r/2 * scale (-D) (N+1), D, mul_pos (half_pos hr) (scale_pos _ _), hD, ?_, ?_⟩
  · exact mul_le_of_le_one_right (half_pos hr).le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (neg_nonpos.mpr hD.le)))
  intro g i hi
  have hp : (L : ℝ)^i ≤ Real.exp (i * (L : ℝ)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ L.coe_nonneg
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) _
  refine (mul_le_mul_of_nonneg_right hp
    (mul_nonneg (mul_pos (half_pos hr) (scale_pos _ _)).le (scale_pos _ _).le)).trans ?_
  rw [mul_assoc (r/2), mul_left_comm _ (r/2)]
  apply mul_le_mul_of_nonneg_left _ (half_pos hr).le
  rw [scale, scale, scale, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have hi' : (i : ℝ) + 1 ≤ 2 * ((N : ℝ) + 1 + g) := by exact_mod_cast hi
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]
  unfold D
  linarith only [mul_le_mul_of_nonneg_right hi'
    (add_nonneg L.coe_nonneg ht.le), L.coe_nonneg]

variable {X : Type} [MetricSpace X] {T : X ≃ X} {K G : Set X}
    {L : ℝ≥0} {r t a ε D : ℝ} {N : ℕ}

/-- Choose the last available marker before time `n-(N+1)`.
The distance at the marker itself uses only the fixed mesh. -/
theorem marker_shadow (hr : 0 < r) (hlip : LipschitzWith L T.symm)
    (htube : ∀ x ∈ G, ∃ z ∈ K, ∀ n : ℕ,
      dist (T.symm^[n] z) (T.symm^[n] x) ≤ (r/2) * scale (-t) n)
    (hε : ε ≤ r/2)
    (hbudget : ∀ g i : ℕ, i + 1 ≤ 2 * (N + 1 + g) →
      (L : ℝ)^i * (ε * scale (-D) g) ≤ (r/2) * scale (-t) (i+1))
    {x y : X} (hx : x ∈ G)
    (hd : ∀ m n : ℕ, (∀ i : ℕ, i < n → T.symm^[i] (T.symm^[m] x) ∉ G) →
      dist (T.symm^[m] x) (T.symm^[m] y) ≤ ε * scale (-D) n)
    (n : ℕ) (hn : N + 1 ≤ n) :
    ∃ l m : ℕ, 0 < l ∧ N ≤ l ∧ l + m = n ∧ ∃ z ∈ K,
      (∀ i : ℕ, i ≤ 2*l →
        dist (T.symm^[i] z) (T.symm^[i] (T.symm^[m] x)) ≤ r * scale (-t) i) ∧
      (∀ i : ℕ, i ≤ 2*l →
        dist (T.symm^[i] z) (T.symm^[i] (T.symm^[m] y)) ≤ r * scale (-t) i) := by
  classical
  let P (j : ℕ) := T.symm^[j] x ∈ G
  let m := Nat.findGreatest P (n - (N+1))
  have hm : m ≤ n - (N+1) := Nat.findGreatest_le _
  have hmem : P m := Nat.findGreatest_spec (Nat.zero_le _) (show P 0 from hx)
  let g := n - (N+1) - m
  let l := n - m
  have hgap : ∀ i : ℕ, i < g → T.symm^[i] (T.symm^[m+1] x) ∉ G := by
    intro i hi
    rw [← Function.iterate_add_apply]
    have h₁ : m < i + (m+1) := by omega
    exact Nat.findGreatest_is_greatest h₁ (by unfold g at hi; omega)
  have hlen : l = N + 1 + g := by unfold l g; omega
  have hsmall (i : ℕ) (hi : i ≤ 2*l) :
      dist (T.symm^[i] (T.symm^[m] x)) (T.symm^[i] (T.symm^[m] y)) ≤
        (r/2) * scale (-t) i := by
    cases i with
    | zero =>
      have h := hd m 0 (by simp)
      simpa only [Function.iterate_zero_apply, scale, Nat.cast_zero, zero_mul, Real.exp_zero, mul_one] using
        h.trans (mul_le_mul_of_nonneg_right hε (scale_pos _ _).le)
    | succ i =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        ← Function.iterate_succ_apply' T.symm m x, ← Function.iterate_succ_apply' T.symm m y]
      refine ((hlip.iterate i).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_pow]
      exact (mul_le_mul_of_nonneg_left (hd (m+1) g hgap) (by positivity)).trans
        (hbudget g i (by omega))
  obtain ⟨z, hz, hz'⟩ := htube _ hmem
  refine ⟨l, m, by omega, by omega, by unfold l; omega, z, hz, ?_, ?_⟩
  · exact fun i _ => (hz' i).trans (mul_le_mul_of_nonneg_right
      (half_le_self hr.le) (scale_pos _ _).le)
  · exact fun i hi => (dist_triangle _ (T.symm^[i] (T.symm^[m] x)) _).trans
      ((add_le_add (hz' i) (hsmall i hi)).trans_eq (by ring))

private theorem marker_window (hr : 0 < r) (hlip : LipschitzWith L T.symm)
    (H : TubeWindows T K r t a N)
    (htube : ∀ x ∈ G, ∃ z ∈ K, ∀ n : ℕ,
      dist (T.symm^[n] z) (T.symm^[n] x) ≤ (r/2) * scale (-t) n)
    (hε : ε ≤ r/2)
    (hbudget : ∀ g i : ℕ, i + 1 ≤ 2 * (N + 1 + g) →
      (L : ℝ)^i * (ε * scale (-D) g) ≤ (r/2) * scale (-t) (i+1))
    {x y : X} (hx : x ∈ G)
    (hd : ∀ m n : ℕ, (∀ i : ℕ, i < n → T.symm^[i] (T.symm^[m] x) ∉ G) →
      dist (T.symm^[m] x) (T.symm^[m] y) ≤ ε * scale (-D) n)
    (n : ℕ) (hn : N + 1 ≤ n) :
    ∃ l : ℕ, 0 < l ∧ l ≤ n ∧
      dist (T.symm^[n] x) (T.symm^[n] y) ≤ scale (-a) l *
        max (dist (T.symm^[n-l] x) (T.symm^[n-l] y))
          (dist (T.symm^[n+l] x) (T.symm^[n+l] y)) := by
  obtain ⟨l, m, hl, hN, h₁, z, hz, hzx, hzy⟩ :=
    marker_shadow hr hlip htube hε hbudget hx hd n hn
  have h := H z hz (T.symm^[m] x) (T.symm^[m] y) l hN hzx hzy
  refine ⟨l, hl, by omega, ?_⟩
  have h₂ : 2*l + m = n+l := by omega
  rw [show n - l = m by omega]
  simpa only [← Function.iterate_add_apply, h₁, h₂] using h

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]

/-- A gap-dependent mesh gives exponential decay of the observed past.
The rate is exactly the one in the finite midpoint estimates. Neither
the comparison point nor the observation needs a regularity hypothesis. -/
theorem marker_decay (hi : Ergodic T.symm μ) (hlip : LipschitzWith L T.symm)
    (hm : MeasurableSet G) (hg : 0 < μ G) (hr : 0 < r) (ht : 0 < t) (ha : 0 < a)
    (H : TubeWindows T K r t a N)
    (htube : ∀ x ∈ G, ∃ z ∈ K, ∀ n : ℕ,
      dist (T.symm^[n] z) (T.symm^[n] x) ≤ (r/2) * scale (-t) n) :
    ∃ ε D : ℝ, 0 < ε ∧ 0 < D ∧ ∀ {I : Type} (w : X → I),
      (∀ᵐ x ∂μ, ∀ n : ℕ, (∀ i : ℕ, i < n → T.symm^[i] x ∉ G) →
        ∀ y, w x = w y → dist x y ≤ ε * scale (-D) n) → PastDecay μ T w a := by
  obtain ⟨ε, D, he, hD, hε, hbudget⟩ := marker_budget hr ht N L
  refine ⟨ε, D, he, hD, ?_⟩
  intro I w hw
  have hall := ae_all_iff.mpr fun m : ℕ =>
    (hi.toMeasurePreserving.iterate m).quasiMeasurePreserving.ae hw
  obtain ⟨U, hU, hUm, hU₀⟩ := exists_measurable_superset_of_null (ae_iff.mp hall)
  have hg' : 0 < μ (G ∩ Uᶜ) := by
    rwa [measure_inter_conull (by rwa [compl_compl])]
  let C := max 1 (diam (univ : Set X))
  have hc : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have hblock (x : X) (hx : x ∈ G ∩ Uᶜ) (y : X) (hp : past T w x = past T w y) :
      ∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] y) ≤ (C * scale a (N+1)) * scale (-a) n := by
    have hh := not_not.mp (mt (@hU x) hx.2)
    apply variable_window_decay_endpoints ha hc
    · exact fun _ => (dist_le_diam_of_mem isCompact_univ.isBounded
        (mem_univ _) (mem_univ _)).trans (le_max_right _ _)
    · exact marker_window hr hlip H htube hε hbudget hx.1
        (fun m n hn => hh m n hn _ (congrFun hp m))
  obtain ⟨B, hb, hB⟩ := return_envelope (T := T) (R := fun x y => past T w x = past T w y)
    hi (fun _ _ hp => funext fun i => congrFun hp (i+1)) (hm.inter hUm.compl) hg'
    ha (mul_pos hc (scale_pos _ _)) hblock
  obtain ⟨V, hV, hVm, hV₀⟩ := exists_measurable_superset_of_null (ae_iff.mp hB)
  refine ⟨Vᶜ, fun x => max 1 (B x), hVm.compl, measure_eq_zero_iff_ae_notMem.mp hV₀,
    measurable_const.max hb, fun _ => le_max_left _ _, ?_⟩
  intro x hx y hxy n
  exact (not_not.mp (mt (@hV x) hx) y hxy n).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (scale_pos _ _).le)

end LedrappierYoung.Recurrent
