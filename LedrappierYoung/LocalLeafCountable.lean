import LedrappierYoung.LeafCountable

/-!
# Countability from local fast leaves

The cutoff may vary from point to point. A countable dense subset
provides reference points. For each pair, the strict fast condition
allows a slightly larger rational cutoff. This still gives a leaf
containing the pair and only makes the label test easier to satisfy.
-/

open Metric Set SmoothDynamics.FastLeaves

namespace LedrappierYoung

variable {X : Type} [MetricSpace X] [CompactSpace X] {T : X ≃ X}
    {Y : Set X} {I : Type} {l : X → I}

/-- Near each point the set lies in a fast leaf, and the label is
locally constant there for the corresponding weighted distance.
The pointwise cutoffs need not be measurable or countably valued. -/
theorem countable_of_local_leaf_variable
    (h : ∀ y ∈ Y, ∃ b : ℝ,
      (∃ ρ : ℝ, 0 < ρ ∧ ∀ z ∈ Y, dist y z < ρ → z ∈ leaf T b y) ∧
      (∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ Y,
        (∀ n : ℕ, dist (T.symm^[n] y) (T.symm^[n] z) ≤ δ * scale (-b) n) → l z = l y)) :
    (l '' Y).Countable := by
  obtain ⟨D, hD, hsub, hd⟩ := TopologicalSpace.exists_countable_dense_subset Y
  let piece (x : X) (q : ℚ) := {y ∈ Y | y ∈ leaf T q x ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ Y,
      (∀ n : ℕ, dist (T.symm^[n] y) (T.symm^[n] z) ≤ δ * scale (-(q : ℝ)) n) → l z = l y}
  have hc (x : X) (q : ℚ) : (l '' piece x q).Countable := by
    apply countable_leaf_labels (T := T) (x := x) (b := q) (Y := piece x q)
      (fun _ hy => hy.2.1)
    intro y hy
    obtain ⟨δ, hδ, hlabel⟩ := hy.2.2
    exact ⟨δ, hδ, fun z hz => hlabel z hz.1⟩
  have hcount : (⋃ x ∈ D, ⋃ q : ℚ, l '' piece x q).Countable :=
    hD.biUnion fun x _ => countable_iUnion (hc x)
  apply hcount.mono
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨b, ⟨ρ, hρ, hnear⟩, δ, hδ, hlabel⟩ := h y hy
  obtain ⟨x, hx, hxD⟩ := mem_closure_iff_nhds.mp (hd hy) _ (ball_mem_nhds y hρ)
  have hyx := SmoothDynamics.FastLeaves.mem_symm
    (hnear x (hsub hxD) (by rwa [dist_comm, ← mem_ball]))
  obtain ⟨r, hr, C, hC, hdist⟩ := mem_iff_exp_bound.mp hyx
  obtain ⟨q, hbq, hqr⟩ := exists_rat_btwn hr
  have hyq : y ∈ leaf T q x := mem_iff_exp_bound.mpr ⟨r, hqr, C, hC, hdist⟩
  refine mem_iUnion₂.mpr ⟨x, hxD, mem_iUnion.mpr ⟨q, y, ⟨hy, hyq, δ, hδ, ?_⟩, rfl⟩⟩
  intro z hz htest
  apply hlabel z hz
  intro n
  exact (htest n).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (neg_le_neg hbq.le) (Nat.cast_nonneg n))) hδ.le)

/-- A fixed cutoff suffices even when the set lies in the corresponding
leaf only in an ordinary neighbourhood of each of its points. -/
theorem countable_of_local_leaf {b : ℝ}
    (hY : ∀ y ∈ Y, ∃ ρ : ℝ, 0 < ρ ∧ ∀ z ∈ Y, dist y z < ρ → z ∈ leaf T b y)
    (hl : ∀ y ∈ Y, ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ Y,
      (∀ n : ℕ, dist (T.symm^[n] y) (T.symm^[n] z) ≤ δ * scale (-b) n) → l z = l y) :
    (l '' Y).Countable :=
  countable_of_local_leaf_variable (T := T) fun y hy => ⟨b, hY y hy, hl y hy⟩

end LedrappierYoung
