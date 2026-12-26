import LedrappierYoung.WeightedWindows
import LedrappierYoung.TubeObservation

/-!
# Weighted midpoint estimates on marked windows

The grid resolves a common reference segment across each marker gap.
Its weighted midpoint estimate is transported from the start of the
segment to time zero. The resulting decay is uniform on the intersection
of a past fibre with a fast leaf, even when the entire fibre need not
contract.
-/

open Filter MeasureTheory Metric Set SmoothDynamics.Subordinate SmoothDynamics.FastLeaves
open scoped NNReal

namespace LedrappierYoung

namespace Recurrent

variable {X : Type} [MetricSpace X] {T : X ≃ X} {K G : Set X}
    {L : ℝ≥0} {r t a b ε D : ℝ} {N : ℕ}

/-- Restore the weight at the marker before comparing the two endpoints. -/
private theorem weighted_marker_window (hr : 0 < r) (hlip : LipschitzWith L T.symm)
    (H : WeightedWindows T K r t a b N)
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
      scale b n * dist (T.symm^[n] x) (T.symm^[n] y) ≤ scale (-a) l *
        max (scale b (n-l) * dist (T.symm^[n-l] x) (T.symm^[n-l] y))
          (scale b (n+l) * dist (T.symm^[n+l] x) (T.symm^[n+l] y)) := by
  obtain ⟨l, m, hl, hN, h₁, z, hz, hzx, hzy⟩ :=
    marker_shadow hr hlip htube hε hbudget hx hd n hn
  have h := H z hz (T.symm^[m] x) (T.symm^[m] y) l hN hzx hzy
  simp only [← Function.iterate_add_apply] at h
  have hs (j : ℕ) : scale b (j + m) = scale b m * scale b j := by
    simp only [scale, Nat.cast_add, add_mul, Real.exp_add]
    exact mul_comm _ _
  have hmax (u v : ℝ) : scale b m * max u v ≤ max (scale b m * u) (scale b m * v) := by
    rcases max_choice u v with e | e
    · rw [e]; exact le_max_left _ _
    · rw [e]; exact le_max_right _ _
  refine ⟨l, hl, by omega, ?_⟩
  rw [show n - l = m by omega, show n + l = 2*l + m by omega, ← h₁, hs l, hs (2*l),
    mul_assoc (scale b m) (scale b l), mul_assoc (scale b m) (scale b (2*l))]
  refine (mul_le_mul_of_nonneg_left h (scale_pos b m).le).trans ?_
  rw [mul_left_comm (scale b m) (scale (-a) l)]
  exact mul_le_mul_of_nonneg_left (hmax _ _) (scale_pos _ _).le

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]

/-- On a fast leaf the weighted distance tends to zero. The windows give
an additional uniform rate on the marker, and recurrence extends that
rate to almost every centre with a measurable prefactor. -/
theorem weighted_marker_decay (hi : Ergodic T.symm μ) (hlip : LipschitzWith L T.symm)
    (hm : MeasurableSet G) (hg : 0 < μ G) (hr : 0 < r) (ht : 0 < t) (ha : 0 < a)
    (hb₀ : 0 < b) (H : WeightedWindows T K r t a b N)
    (htube : ∀ x ∈ G, ∃ z ∈ K, ∀ n : ℕ,
      dist (T.symm^[n] z) (T.symm^[n] x) ≤ (r/2) * scale (-t) n) :
    ∃ ε D : ℝ, 0 < ε ∧ 0 < D ∧ ∀ {I : Type} (w : X → I),
      (∀ᵐ x ∂μ, ∀ n : ℕ, (∀ i : ℕ, i < n → T.symm^[i] x ∉ G) →
        ∀ y, w x = w y → dist x y ≤ ε * scale (-D) n) → FastDecay μ T w b (b+a) := by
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
  let R (x y : X) := past T w x = past T w y ∧ y ∈ leaf T b x
  have hblock (x : X) (hx : x ∈ G ∩ Uᶜ) (y : X) (hp : R x y) :
      ∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] y) ≤
        (C * scale (b+a) (N+1)) * scale (-(b+a)) n := by
    have hh := not_not.mp (mt (@hU x) hx.2)
    apply weighted_decay ha hb₀ hc
    · exact fun _ => (dist_le_diam_of_mem isCompact_univ.isBounded
        (mem_univ _) (mem_univ _)).trans (le_max_right _ _)
    · simpa only [scale, mul_comm b] using weighted_dist_tendsto_zero hp.2
    · exact weighted_marker_window hr hlip H htube hε hbudget hx.1
        (fun m n hn => hh m n hn _ (congrFun hp.1 m))
  have hback (x y : X) (hp : R x y) : R (T.symm x) (T.symm y) :=
    ⟨funext fun i => congrFun hp.1 (i+1), leaf_shift hp.2 1⟩
  obtain ⟨B, hb, hB⟩ := return_envelope (T := T) (R := R) hi hback
    (hm.inter hUm.compl) hg' (add_pos hb₀ ha) (mul_pos hc (scale_pos _ _)) hblock
  obtain ⟨V, hV, hVm, hV₀⟩ := exists_measurable_superset_of_null (ae_iff.mp hB)
  refine ⟨Vᶜ, fun x => max 1 (B x), hVm.compl, measure_eq_zero_iff_ae_notMem.mp hV₀,
    measurable_const.max hb, fun _ => le_max_left _ _, ?_⟩
  intro x hx y hxy hy n
  exact (not_not.mp (mt (@hV x) hx) y ⟨hxy, hy⟩ n).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (scale_pos _ _).le)

end Recurrent

open Recurrent

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ X} {K : Set X}
    {r t a b β : ℝ} {N m : ℕ} {π : X → Fin m → ℝ} {L L' P J : ℝ≥0}

/-- Mark a half-radius tube, then choose the mesh to pay for each
gap between visits. The clearance rate can be any `β > t`. -/
theorem WeightedWindows.observation (H : WeightedWindows T K r t a b N) (hi : Ergodic T.symm μ)
    (hT : LipschitzWith L T) (hi' : LipschitzWith L' T.symm)
    (hπ : LipschitzWith P π) (hj : AntilipschitzWith J π) (hK : IsCompact K)
    (hμ : 0 < μ K) (hr : 0 < r) (ht : 0 < t) (ha : 0 < a) (hb : t < β) (hb₀ : 0 < b) :
    ∃ w : X → ℕ × (Fin m → ℤ), Measurable w ∧ BoundedBranches T w ∧
      ClearPast μ T w univ β ∧ FastDecay μ T w b (b+a) := by
  obtain ⟨G, hm, hg, htube, hclear⟩ :=
    marker_tube hi.toMeasurePreserving hi'.continuous hK hμ (half_pos hr) ht hb
  obtain ⟨ε, D, he, hd, hdecay⟩ := weighted_marker_decay hi hi' hm hg hr ht ha hb₀ H htube
  obtain ⟨w, hw, hbr, hc, hmesh⟩ :=
    marker_grid hi hT hπ hj hm hg (ht.trans hb) hclear he hd
  exact ⟨w, hw, hbr, hc, hdecay w hmesh⟩

end LedrappierYoung
