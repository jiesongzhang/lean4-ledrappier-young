import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A uniform Hölder derivative estimate on compact patches

Only the centres need to form a compact set. A Lebesgue number for the finite
cover gives control of nearby points even when they lie outside that set.
-/

open Metric Set Filter
open scoped Topology

namespace LedrappierYoung

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : V → V} {α : ℝ}

/-- Hölder control of the derivative on a neighbourhood, with a local constant. -/
def HolderDerivativeAt (g : V → V) (α : ℝ) (x : V) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ s ∈ 𝓝 x, (∀ y ∈ s, DifferentiableAt ℝ g y) ∧
    ∀ y ∈ s, ∀ z ∈ s, ‖fderiv ℝ g y - fderiv ℝ g z‖ ≤ C * dist y z ^ α

theorem HolderDerivativeAt.of_contDiffAt {x : V} (h : ContDiffAt ℝ 2 g x) :
    HolderDerivativeAt g 1 x := by
  obtain ⟨C, t, ht, hl⟩ := (h.fderiv_right (m := 1) (by norm_num)).exists_lipschitzOnWith
  have he : {y | DifferentiableAt ℝ g y} ∈ 𝓝 x := by
    filter_upwards [h.eventually (by norm_num)] with y hy
    exact hy.differentiableAt (by norm_num)
  refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left _ _), _, inter_mem ht he,
    fun _ hy => hy.2, fun y hy z hz => ?_⟩
  rw [← dist_eq_norm, Real.rpow_one]
  exact (hl.dist_le_mul _ hy.1 _ hz.1).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)

theorem compact_derivative {K S : Set V} (hK : IsCompact K) (hS : IsOpen S) (hs : K ⊆ S)
    (h : ∀ x ∈ K, HolderDerivativeAt g α x) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ x ∈ K, ∀ y ∈ closedBall x r,
      y ∈ S ∧ DifferentiableAt ℝ g y ∧ ‖fderiv ℝ g y - fderiv ℝ g x‖ ≤ C * dist y x ^ α := by
  have loc (i : K) : ∃ (C : ℝ) (s : Set V), i.val ∈ s ∧ IsOpen s ∧
      (∀ y ∈ s, y ∈ S ∧ DifferentiableAt ℝ g y) ∧
      ∀ y ∈ s, ∀ z ∈ s, ‖fderiv ℝ g y - fderiv ℝ g z‖ ≤ C * dist y z ^ α := by
    obtain ⟨C, _, t, ht, hd, hl⟩ := h i i.property
    obtain ⟨s, hst, ho, hi⟩ :=
      _root_.mem_nhds_iff.mp (inter_mem (hS.mem_nhds (hs i.property)) ht)
    exact ⟨C, s, hi, ho, fun _ hy => ⟨(hst hy).1, hd _ (hst hy).2⟩,
      fun _ hy _ hz => hl _ (hst hy).2 _ (hst hz).2⟩
  choose C s hi ho hd hl using loc
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover s ho (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hi _⟩)
  obtain ⟨D, hD⟩ := (t.finite_toSet.image C).bddAbove
  obtain ⟨r, hr, hcover⟩ := lebesgue_number_lemma_of_metric (c := fun i : t => s i) hK
    (fun i => ho i) (by simpa only [iUnion_subtype] using ht)
  refine ⟨r/2, max 1 D, half_pos hr, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro x hx y hy
  obtain ⟨i, hsub⟩ := hcover x hx
  have hy' := hsub (closedBall_subset_ball (half_lt_self hr) hy)
  refine ⟨(hd _ _ hy').1, (hd _ _ hy').2, ?_⟩
  exact (hl _ _ hy' _ (hsub (mem_ball_self hr))).trans
    (mul_le_mul_of_nonneg_right ((hD (mem_image_of_mem _ i.property)).trans (le_max_right _ _))
      (Real.rpow_nonneg dist_nonneg _))

end LedrappierYoung
