import LedrappierYoung.AmbientCharts
import LedrappierYoung.AmbientDerivative

/-!
# Global Lipschitz bounds from ambient charts

At a fixed small radius the derivative error is at most half the
conorm bound. This gives two-sided control of chords based at each
chart centre. Uniform continuity brings nearby pairs into the charts
and compactness controls the remaining pairs.
-/

open Metric Set
open scoped NNReal

namespace LedrappierYoung

variable {X V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : X → V → V} {A : X → V →L[ℝ] V} {M α K : ℝ}

/-- The same radius and constants work at all centres. -/
private theorem ambient_radial_bounds (F : AmbientDerivative univ f A M α)
    (h₀ : ∀ x, f x 0 = 0) (hk : 1 ≤ K)
    (hA : ∀ x v, ‖A x v‖ ≤ K * ‖v‖ ∧ ‖v‖ ≤ K * ‖A x v‖) :
    ∃ r > 0, ∀ x v, ‖v‖ ≤ r →
      ‖f x v‖ ≤ 2 * K * ‖v‖ ∧ ‖v‖ ≤ 2 * K * ‖f x v‖ := by
  have hm : 0 < M := zero_lt_one.trans_le F.size
  have hK : 0 < K := zero_lt_one.trans_le hk
  let ε := (2 * K)⁻¹
  have he : 0 < ε := by unfold ε; positivity
  let r := min 3 ((ε / M) ^ α⁻¹)
  have hr : 0 < r := lt_min (by norm_num) (Real.rpow_pos_of_pos (div_pos he hm) _)
  refine ⟨r, hr, fun x v hv => ?_⟩
  have hs : closedBall (0 : V) r ⊆ closedBall 0 3 := closedBall_subset_closedBall (min_le_left _ _)
  have herr (w : V) (hw : w ∈ closedBall (0 : V) r) :
      ‖fderiv ℝ (f x) w - A x‖ ≤ ε := by
    rw [← (F.linear x (mem_univ x)).fderiv]
    refine (F.holder x (mem_univ x) w (hs hw)).trans ?_
    have hd := (mem_closedBall.mp hw).trans (min_le_right _ _)
    refine (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg hd F.exponent.le) hm.le).trans_eq ?_
    rw [Real.rpow_inv_rpow (div_pos he hm).le F.exponent.ne', mul_div_cancel₀ _ hm.ne']
  have h := (convex_closedBall (0 : V) r).norm_image_sub_le_of_norm_fderiv_le'
    (fun w hw => F.diff x (mem_univ x) w (hs hw)) herr (mem_closedBall_self hr.le)
    (show v ∈ closedBall (0 : V) r by rwa [mem_closedBall, dist_zero_right])
  rw [h₀, sub_zero, sub_zero] at h
  obtain ⟨hu, hl⟩ := hA x v
  constructor
  · have he' : ε ≤ K := (inv_le_one_of_one_le₀ (by linarith only [hk] : 1 ≤ 2 * K)).trans hk
    linarith only [norm_le_norm_sub_add (f x v) (A x v), hu,
      h.trans (mul_le_mul_of_nonneg_right he' (norm_nonneg _))]
  · have hl' := norm_le_norm_sub_add (A x v) (f x v)
    rw [norm_sub_rev] at hl'
    have h' := mul_le_mul_of_nonneg_left (hl'.trans (add_le_add h le_rfl)) hK.le
    rw [mul_add, ← mul_assoc, show K * ε = 1 / 2 by unfold ε; field_simp] at h'
    linarith only [hl, h']

variable [MetricSpace X] [CompactSpace X]

/-- Uniform continuity guarantees that both the input and the output
lie in the prescribed local range for sufficiently close pairs. -/
private theorem lipschitz_of_close_pairs {g : X → X} (hg : Continuous g)
    {r C : ℝ} (hr : 0 < r) (h : ∀ x y, dist x y ≤ r → dist (g x) (g y) ≤ r →
      dist (g x) (g y) ≤ C * dist x y) :
    ∃ L : ℝ≥0, LipschitzWith L g := by
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hg) r hr
  let s := min r δ
  have hs : 0 < s := lt_min hr hδ
  let D := diam (univ : Set X)
  have hD : 0 ≤ D := diam_nonneg
  refine ⟨⟨max C (D / s), (div_nonneg hD hs.le).trans (le_max_right _ _)⟩,
    LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  change dist (g x) (g y) ≤ max C (D / s) * dist x y
  rcases lt_or_ge (dist x y) s with hxy | hxy
  · obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hxy
    exact (h x y h₁.le (hclose h₂).le).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  · have hd : dist (g x) (g y) ≤ D :=
      dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)
    refine hd.trans ?_
    exact (div_mul_cancel₀ D hs.ne').symm.le.trans
      (mul_le_mul (le_max_right _ _) hxy hs.le ((div_nonneg hD hs.le).trans (le_max_right _ _)))

variable [MeasurableSpace X] [MeasurableSpace V]
    {T : X ≃ X} {D : X → Set X} {p : X → X → V} {B u : ℝ}

/-- Uniform ambient chart and derivative bounds give global Lipschitz
bounds for the dynamics and its inverse. -/
theorem AmbientCharts.bilipschitz (P : AmbientCharts T univ D p f B)
    (F : AmbientDerivative univ f A M α) (hu : 0 < u)
    (hball : ∀ x, closedBall x u ⊆ D x) (hk : 1 ≤ K)
    (hA : ∀ x v, ‖A x v‖ ≤ K * ‖v‖ ∧ ‖v‖ ≤ K * ‖A x v‖)
    (ht : Continuous T) (hi : Continuous T.symm) :
    ∃ L N : ℝ≥0, LipschitzWith L T ∧ LipschitzWith N T.symm := by
  have hB := zero_lt_one.trans_le P.size
  have h₀ (x : X) : f x 0 = 0 := by
    obtain ⟨hx, hpx⟩ := P.origin x (mem_univ x)
    obtain ⟨hy, hpy⟩ := P.origin (T.symm x) (mem_univ _)
    have h := (P.step x (mem_univ x) x hx _ hy).mpr rfl
    rwa [hpx, hpy] at h
  obtain ⟨r, hr, hrad⟩ := ambient_radial_bounds F h₀ hk hA
  let s := min u (r / B)
  have hs : 0 < s := lt_min hu (div_pos hr hB)
  have hcoord (x y : X) (hxy : dist x y ≤ s) :
      y ∈ D x ∧ ‖p x y‖ ≤ B * dist x y ∧ dist x y ≤ B * ‖p x y‖ := by
    have hy := hball x (show y ∈ closedBall x u by
      rw [mem_closedBall, dist_comm]
      exact hxy.trans (min_le_left _ _))
    obtain ⟨hx, hpx⟩ := P.origin x (mem_univ x)
    refine ⟨hy, ?_⟩
    simpa only [hpx, dist_zero_left] using
      And.intro (P.read x (mem_univ x) x hx y hy) (P.write x (mem_univ x) x hx y hy)
  let C := B * (2 * K) * B
  have lift {v w a b : ℝ} (hv : a ≤ B * v) (hw : w ≤ B * b) (h : v ≤ 2 * K * w) :
      a ≤ C * b := by
    refine hv.trans ((mul_le_mul_of_nonneg_left
      (h.trans (mul_le_mul_of_nonneg_left hw (by positivity))) hB.le).trans_eq ?_)
    unfold C
    ring
  have both (x y : X) (hxy : dist x y ≤ s) (hprev : dist (T.symm x) (T.symm y) ≤ s) :
      dist (T.symm x) (T.symm y) ≤ C * dist x y ∧ dist x y ≤ C * dist (T.symm x) (T.symm y) := by
    obtain ⟨hy, h₁, h₂⟩ := hcoord x y hxy
    obtain ⟨hy', h₃, h₄⟩ := hcoord _ _ hprev
    have hp : ‖p x y‖ ≤ r :=
      h₁.trans ((le_div_iff₀' hB).mp (hxy.trans (min_le_right _ _)))
    have h := hrad x (p x y) hp
    rw [(P.step x (mem_univ x) y hy _ hy').mpr rfl] at h
    exact ⟨lift h₄ h₁ h.1, lift h₂ h₃ h.2⟩
  obtain ⟨N, hN⟩ := lipschitz_of_close_pairs hi hs fun x y h h' => (both x y h h').1
  have hf (x y : X) (h : dist x y ≤ s) (h' : dist (T x) (T y) ≤ s) :
      dist (T x) (T y) ≤ C * dist x y := by
    have hh := both (T x) (T y) h'
    rw [T.symm_apply_apply, T.symm_apply_apply] at hh
    exact (hh h).2
  obtain ⟨L, hL⟩ := lipschitz_of_close_pairs ht hs hf
  exact ⟨L, N, hL, hN⟩

end LedrappierYoung
