import LedrappierYoung.PlaqueInterior

/-!
# Local equality of an atom with a parametrized disk

The return estimate is uniform over the entire atom at a typical centre.
A disk which captures nearby points with that estimate therefore contains
the germ of the atom. Clearance gives the reverse inclusion on the common
regular set.
-/

open Filter Metric MeasureTheory Set InvariantGraphs
open SmoothDynamics.FastLeaves SmoothDynamics.Subordinate
open scoped Topology

namespace LedrappierYoung.Recurrent

variable {X I : Type} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ X} {w : X → I} {V W : Set X} {q : ℕ} {τ χ : ℕ → ℝ} {L : ℕ → Label X}

/-- Locally the atom is exactly the trace on `W` of a bi-Lipschitz disk
with a uniform backward contraction estimate. The parametrization is
required to satisfy the bounds only on the closed unit ball. -/
def AtomDisk (T : X ≃ X) (W : Set X) (L : Label X) (t : ℝ)
    (S : Type) [NormedAddCommGroup S] (x : X) : Prop :=
  ∃ (j : S → X) (B C r : ℝ), j 0 = x ∧ 0 < B ∧ 0 < C ∧ 0 < r ∧
    (∀ s, ‖s‖ ≤ 1 → ∀ n : ℕ,
      dist (T.symm^[n] x) (T.symm^[n] (j s)) ≤ B * scale (-t) n) ∧
    (∀ s, ‖s‖ ≤ 1 → ∀ u, ‖u‖ ≤ 1 → dist s u ≤ C * dist (j s) (j u) ∧
      dist (j s) (j u) ≤ B * dist s u) ∧
    ∀ y, dist x y < r → (L.l x = L.l y ↔ y ∈ W ∧ ∃ s, ‖s‖ ≤ 1 ∧ j s = y)

variable [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure μ]
    {S : Type} [NormedAddCommGroup S]

/-- At each positive level, compare the disk rate `t` with a faster
rate `v` available for the atom. The disk need only capture the germ of
each fixed-prefactor family at the faster rate. -/
theorem Tower.atom_disk (H : Tower μ T w V q τ χ W L)
    (hi : Ergodic T.symm μ) (hc : Continuous T.symm) {b t v B : ℝ}
    (hclear : ClearPast μ T w univ b) (hb : 0 < b)
    (i : ℕ) (hi₁ : 1 ≤ i) (hiq : i ≤ q)
    (ht : max b (τ i) < t) (htv : t < v) (hv : v < χ i) (hB : 0 < B)
    (hd : ∀ᵐ x ∂μ, ∃ (j : S → X) (C : ℝ), j 0 = x ∧
      (∀ s, ‖s‖ ≤ 1 → ∀ n : ℕ,
        dist (T.symm^[n] x) (T.symm^[n] (j s)) ≤ B * scale (-t) n) ∧
      (∀ s, ‖s‖ ≤ 1 → ∀ u, ‖u‖ ≤ 1 → dist s u ≤ C * dist (j s) (j u) ∧
        dist (j s) (j u) ≤ B * dist s u) ∧
      ∀ D : ℝ, 0 < D → ∀ᶠ y in 𝓝 x, (∀ n : ℕ,
        dist (T.symm^[n] x) (T.symm^[n] y) ≤ D * scale (-v) n) →
          ∃ s, ‖s‖ ≤ 1 ∧ j s = y) :
    ∀ᵐ x ∂μ, AtomDisk T W (L i) t S x := by
  obtain ⟨hbt, hτt⟩ := max_lt_iff.mp ht
  have ht' := (hb.trans hbt).trans htv
  have code := H.codes i hi₁ hiq
  obtain ⟨K, A, hK, hk, hA, hblock⟩ :=
    code.block H.subset (H.data.blocks i hi₁ hiq) (H.data.gap i hi₁ hiq) hv
  have hback (x y : X) (he : (L i).l x = (L i).l y) :
      (L i).l (T.symm x) = (L i).l (T.symm y) :=
    code.back H.invariant _ _ (by simpa only [T.apply_symm_apply])
  obtain ⟨D, _, hD⟩ := return_envelope hi hback hK hk ht' hA hblock
  filter_upwards [H.full, hclear, hd, hD] with x hx hcl hdx hout
  obtain ⟨δ, hδ, he⟩ := hcl
  obtain ⟨j, C, hzero, hf, hl, hcover⟩ := hdx
  have hmem := (hcover (max 1 (D x)) (lt_max_of_lt_left zero_lt_one)).and
    (weighted_near_of_decay hc hbt hB hδ x)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hmem
  refine ⟨j, B, max 1 C, r, hzero, hB, lt_max_of_lt_left zero_lt_one, hr, hf, ?_, ?_⟩
  · intro s hs u hu
    obtain ⟨h₁, h₂⟩ := hl s hs u hu
    exact ⟨h₁.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg), h₂⟩
  intro y hy
  obtain ⟨hin, hnear⟩ := hsub (show y ∈ ball x r by rwa [mem_ball, dist_comm])
  constructor
  · intro hxy
    refine ⟨?_, hin fun n => (hout y hxy n).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (scale_pos _ _).le)⟩
    rcases (code x y).mp hxy with rfl | h
    · exact hx
    · exact h.2.1
  · rintro ⟨hyW, s, hs, rfl⟩
    have hleaf (a : ℝ) (ha : a < t) : j s ∈ leaf T a x := by
      refine mem_iff_exp_bound.mpr ⟨t, ha, B, hB.le, Eventually.of_forall fun n => ?_⟩
      rw [mul_comm (-t)]
      exact hf s hs n
    exact (code.on_core x hx _ hyW).mpr
      ⟨he _ (mem_univ _) (hleaf b hbt) (hnear (hf s hs)), hleaf _ hτt⟩

end LedrappierYoung.Recurrent
