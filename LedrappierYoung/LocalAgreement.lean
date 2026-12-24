import LedrappierYoung.AtomDisk

/-!
# Local agreement of subordinate labels

The germ of a contracting atom is independent of the chosen coding
if each contraction rate exceeds the other label's cutoff. Both the
radius and the contraction prefactor may depend on the centre.
-/

open Filter Metric MeasureTheory Set InvariantGraphs SmoothDynamics.FastLeaves

namespace LedrappierYoung.Recurrent

variable {X : Type} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ X} {U V W : Set X} {L M : Label X} {v : ℝ}

/-- Nearby members of the atom in the regular set satisfy one backward
bound, with the same prefactor for all such points. -/
def ContractsOnAtom (μ : Measure X) (T : X ≃ X) (W : Set X) (L : Label X) (v : ℝ) : Prop :=
  ∀ᵐ x ∂μ, ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ y ∈ W, dist x y < r → L.l x = L.l y →
    ∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] y) ≤ C * scale (-v) n

/-- A local disk representation supplies the contraction bound. -/
theorem contractsOnAtom_of_disk {S : Type} [NormedAddCommGroup S]
    (hd : ∀ᵐ x ∂μ, AtomDisk T W L v S x) : ContractsOnAtom μ T W L v := by
  filter_upwards [hd] with x hx
  obtain ⟨j, B, _, r, _, hB, _, hr, hdecay, _, hloc⟩ := hx
  refine ⟨B, r, hB, hr, fun y _ hy he => ?_⟩
  obtain ⟨_, s, hs, rfl⟩ := (hloc y hy).mp he
  exact hdecay s hs

private theorem local_inclusion (hi : Continuous T.symm) {b a : ℝ} (hba : b < a)
    (hL : SubordinateAt μ T U L b) (hMc : ContractsOnAtom μ T V M a) :
    ∀ᵐ x ∂μ, ∃ r : ℝ, 0 < r ∧ ∀ y ∈ U ∩ V, dist x y < r →
      M.l x = M.l y → L.l x = L.l y := by
  filter_upwards [hL, hMc] with x hx hx'
  obtain ⟨δ, hδ, hsub, _⟩ := hx
  obtain ⟨C, r, hC, hr, hdecay⟩ := hx'
  obtain ⟨s, hs, hnear⟩ := Metric.mem_nhds_iff.mp
    (weighted_near_of_decay hi hba hC hδ x)
  refine ⟨min r s, lt_min hr hs, fun y hy hxy he => ?_⟩
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hxy
  have hd := hdecay y hy.2 h₁ he
  refine hsub y hy.1 ?_ (hnear (show y ∈ ball x s by rwa [mem_ball, dist_comm]) hd)
  refine mem_iff_exp_bound.mpr ⟨a, hba, C, hC.le, Eventually.of_forall fun n => ?_⟩
  rw [mul_comm (-a)]
  exact hd n

/-- Two subordinate labels have the same local atoms on the common
regular set whenever the two strict cross-rate inequalities hold. -/
theorem local_agreement (hi : Continuous T.symm) {b c a v : ℝ} (h₁ : b < a) (h₂ : c < v)
    (hL : SubordinateAt μ T U L b) (hM : SubordinateAt μ T V M c)
    (hLc : ContractsOnAtom μ T U L v) (hMc : ContractsOnAtom μ T V M a) :
    ∀ᵐ x ∂μ, ∃ r : ℝ, 0 < r ∧ ∀ y ∈ U ∩ V, dist x y < r →
      (L.l x = L.l y ↔ M.l x = M.l y) := by
  filter_upwards [local_inclusion hi h₁ hL hMc, local_inclusion hi h₂ hM hLc] with x hx hx'
  obtain ⟨r, hr, hML⟩ := hx
  obtain ⟨s, hs, hLM⟩ := hx'
  refine ⟨min r s, lt_min hr hs, fun y hy hxy => ?_⟩
  obtain ⟨h, h'⟩ := lt_min_iff.mp hxy
  exact ⟨hLM y ⟨hy.2, hy.1⟩ h', hML y hy h⟩

end LedrappierYoung.Recurrent
