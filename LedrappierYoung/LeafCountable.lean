import LedrappierYoung.Slack
import SmoothDynamics.FastLeaves

/-!
# Countability of the labels on a fast leaf

Backward orbit sequences with a common tail estimate can be approximated
on every finite prefix by countably many sequences from the same set.
These sequences realize every label, even for discontinuous dynamics
and without any measurability assumption on the set or label.
-/

open Filter Set SmoothDynamics.FastLeaves
open scoped Topology

namespace LedrappierYoung

/-- A label locally constant for the weighted backward distance assumes
only countably many values on any subset of one strict fast leaf. -/
theorem countable_leaf_labels {X : Type} [MetricSpace X] [CompactSpace X]
    {T : X ≃ X} {x : X} {b : ℝ} {Y : Set X} {I : Type} {l : X → I}
    (hY : ∀ y ∈ Y, y ∈ leaf T b x)
    (hl : ∀ y ∈ Y, ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ Y,
      (∀ n : ℕ, dist (T.symm^[n] y) (T.symm^[n] z) ≤ δ * scale (-b) n) → l z = l y) :
    (l '' Y).Countable := by
  let r (k : ℕ) := 1 / ((k : ℝ) + 1)
  let orbit (y : X) (n : ℕ) := T.symm^[n] y
  let piece (k N : ℕ) := {y ∈ Y | ∀ n ≥ N, dist (orbit x n) (orbit y n) < r k * scale (-b) n}
  choose D hc hs hd using fun k N : ℕ =>
    TopologicalSpace.exists_countable_dense_subset (orbit '' piece k N)
  let read (w : ℕ → X) := l (w 0)
  have hcount : (⋃ k, ⋃ N, read '' D k N).Countable :=
    countable_iUnion fun k => countable_iUnion fun N => (hc k N).image read
  apply hcount.mono
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨δ, hδ, hlocal⟩ := hl y hy
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hδ)
  have hsmall : r k + r k ≤ δ := by unfold r; linarith only [hk]
  have htail : ∀ᶠ n in atTop, dist (orbit x n) (orbit y n) < r k * scale (-b) n := by
    apply eventually_dist_lt (hY y hy) (R := fun n => r k * scale (-b) n)
      (a := r k) (by unfold r; positivity)
    exact Eventually.of_forall fun n =>
      (congrArg (fun t => r k * Real.exp t) (mul_comm (-b) (n : ℝ))).le
  obtain ⟨N, hN⟩ := eventually_atTop.mp htail
  have hy' : orbit y ∈ closure (D k N) := hd k N ⟨y, ⟨hy, hN⟩, rfl⟩
  have hfin : ∀ᶠ w in 𝓝 (orbit y), ∀ n ∈ Finset.range N,
      dist (orbit y n) (w n) < δ * scale (-b) n := by
    refine (eventually_all_finset _).mpr fun n _ => ?_
    have he : Continuous (fun w : ℕ → X => w n) := continuous_apply n
    exact (continuous_const.dist he).continuousAt.eventually
      (gt_mem_nhds (by simpa using mul_pos hδ (scale_pos (-b) n)))
  obtain ⟨w, hw, hwD⟩ := mem_closure_iff_nhds.mp hy' _ hfin
  obtain ⟨z, hz, rfl⟩ := hs k N hwD
  refine mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨N, orbit z, hwD, ?_⟩⟩
  change l z = l y
  apply hlocal z hz.1
  intro n
  rcases lt_or_ge n N with hn | hn
  · exact (hw n (Finset.mem_range.mpr hn)).le
  calc
    dist (orbit y n) (orbit z n) ≤ dist (orbit x n) (orbit y n) + dist (orbit x n) (orbit z n) := by
      rw [dist_comm (orbit x n) (orbit y n)]
      exact dist_triangle _ _ _
    _ ≤ r k * scale (-b) n + r k * scale (-b) n := add_le_add (hN n hn).le (hz.2 n hn).le
    _ ≤ δ * scale (-b) n := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right hsmall (scale_pos _ _).le

end LedrappierYoung
