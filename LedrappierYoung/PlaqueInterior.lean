import LedrappierYoung.AdaptiveFormula
import LedrappierYoung.DiskTracking

/-!
# Relative interior on exponentially contracting plaques

On a family with fixed contraction constants, a sufficiently small ordinary
neighbourhood satisfies a stronger weighted backward estimate. This gives
relative interior of the partition atom in any such family through the
centre, including parametrized disks.
-/

open Filter Metric InvariantGraphs SmoothDynamics.FastLeaves SmoothDynamics.Subordinate
open scoped Topology

namespace LedrappierYoung.Recurrent

variable {X I : Type} [MetricSpace X] [MeasurableSpace X] {T : X ≃ X}
    {W : Set X} {L : Label X} {τ : ℝ} {x : X} {w : X → I}

/-- For each uniform backward contraction estimate faster than the cutoff,
the atom contains a relative neighbourhood of the centre. The neighbourhood
can depend on both constants in the estimate. -/
def PlaqueInterior (T : X ≃ X) (W : Set X) (L : Label X) (τ : ℝ) (x : X) : Prop :=
  ∀ a : ℝ, max 0 τ < a → ∀ C : ℝ, 0 < C → ∃ r : ℝ, 0 < r ∧
    ∀ y ∈ W, dist x y < r →
      (∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] y) ≤ C * scale (-a) n) →
      L.l x = L.l y

omit [MeasurableSpace X] in
/-- Uniform exponential decay improves to a small prefactor at any
strictly slower rate near the centre, by continuity on a finite prefix. -/
theorem weighted_near_of_decay (hi : Continuous T.symm) {b a C δ : ℝ} (hba : b < a)
    (hC : 0 < C) (hδ : 0 < δ) (x : X) :
    ∀ᶠ y in 𝓝 x, (∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] y) ≤ C * scale (-a) n) →
      ∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] y) ≤ δ * scale (-b) n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (eventually_mul_scale_lt (div_pos hC hδ) (neg_lt_neg hba))
  have hfin : ∀ᶠ y in 𝓝 x, ∀ n ∈ Finset.range N,
      dist (T.symm^[n] x) (T.symm^[n] y) < δ * scale (-b) n := by
    refine (eventually_all_finset _).mpr fun n _ => ?_
    exact (continuous_const.dist (hi.iterate n)).continuousAt.eventually
      (gt_mem_nhds (by simpa using mul_pos hδ (scale_pos (-b) n)))
  filter_upwards [hfin] with y hy hd n
  rcases lt_or_ge n N with hn | hn
  · exact (hy n (Finset.mem_range.mpr hn)).le
  · refine (hd n).trans ?_
    rw [← div_le_iff₀' hδ, ← div_mul_eq_mul_div]
    exact (hN n hn).le

/-- The uniform estimate already gives clearance on the tail at half
the rate. Continuity deals with just the finitely many earlier times. -/
theorem plaque_interior (hi : Continuous T.symm)
    (ha : ∀ y ∈ W, past T w x = past T w y → y ∈ leaf T τ x → L.l x = L.l y)
    (hc : ∀ b : ℝ, 0 < b → ∃ δ : ℝ, 0 < δ ∧ ∀ y,
      (∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] y) ≤ δ * scale (-b) n) →
        past T w x = past T w y) :
    PlaqueInterior T W L τ x := by
  intro a ha' C hC
  obtain ⟨hp, ht⟩ := max_lt_iff.mp ha'
  obtain ⟨δ, hδ, he⟩ := hc _ (half_pos hp)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
    (weighted_near_of_decay hi (half_lt_self hp) hC hδ x)
  refine ⟨r, hr, fun y hy hxy hd => ha y hy (he y ?_) ?_⟩
  · exact hsub (show y ∈ ball x r by rwa [mem_ball, dist_comm]) hd
  · refine mem_iff_exp_bound.mpr ⟨a, ht, C, hC.le, Eventually.of_forall fun n => ?_⟩
    rw [mul_comm (-a)]
    exact hd n

variable {S : Type} [NormedAddCommGroup S] {j : S → X} {a C : ℝ}

/-- The preimage of the atom on a parametrized plaque contains a closed
ball of positive radius relative to the regular set. Only continuity at
the centre and a common decay bound on the unit ball are needed. -/
theorem PlaqueInterior.disk (H : PlaqueInterior T W L τ x)
    (ha : max 0 τ < a) (hC : 0 < C) (hj : Tendsto j (𝓝 0) (𝓝 x))
    (hf : ∀ s, ‖s‖ ≤ 1 → ∀ n : ℕ,
      dist (T.symm^[n] x) (T.symm^[n] (j s)) ≤ C * scale (-a) n) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ s, ‖s‖ ≤ r → j s ∈ W → L.l x = L.l (j s) := by
  obtain ⟨δ, hδ, h⟩ := H a ha C hC
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hj (ball_mem_nhds x hδ))
  refine ⟨min r 1, lt_min hr zero_lt_one, min_le_right _ _, fun s hs hw => ?_⟩
  obtain ⟨hr', hs'⟩ := le_min_iff.mp hs
  have hb : j s ∈ ball x δ := hsub (show s ∈ closedBall (0 : S) r by simpa using hr')
  exact h _ hw (by rwa [dist_comm, ← mem_ball]) (hf s hs')

end LedrappierYoung.Recurrent
