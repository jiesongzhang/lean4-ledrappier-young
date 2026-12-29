import LedrappierYoung.FastPartitionTest
import LedrappierYoung.LocalLeafCountable

/-!
# Partitions subordinate to local fast leaves

The interior cutoff can vary with the point. Containment only asks that
nearby points of an atom belong to the prescribed fast leaf. In particular
the exponential prefactor can vary with the pair. Under these conditions
two partitions at the same rate cut one another's atoms into at most
countably many pieces on a common set of full measure.
-/

open Filter MeasureTheory Set InvariantGraphs SmoothDynamics.FastLeaves

namespace LedrappierYoung

variable {X : Type} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ X} {χ : ℝ} {L M : Label X}

omit [MetricSpace X] in
theorem conull_points {p : X → Prop} (h : ∀ᵐ x ∂μ, p x) :
    ∃ Y : Set X, (∀ᵐ x ∂μ, x ∈ Y) ∧ ∀ x ∈ Y, p x :=
  ⟨{x | p x}, h, fun _ hx => hx⟩

/-- Weighted leafwise interior at one pointwise cutoff and local
containment in the fast leaf at every positive rate below `χ`. -/
def LeafPartition (μ : Measure X) (T : X ≃ X) (χ : ℝ) (L : Label X) : Prop :=
  ∃ Y : Set X, (∀ᵐ x ∂μ, x ∈ Y) ∧ ∀ x ∈ Y,
    (∃ b : ℝ, 0 < b ∧ b < χ ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ Y, y ∈ leaf T b x →
      (∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] y) ≤ δ * scale (-b) n) → L.l x = L.l y) ∧
    ∀ a : ℝ, 0 < a → a < χ → ∃ r : ℝ, 0 < r ∧ ∀ y ∈ Y, dist x y < r →
      L.l x = L.l y → y ∈ leaf T a x

/-- Take a common full set for the contraction estimates at rational
rates. Each desired leaf inclusion uses just one faster rational rate. -/
theorem FastPartition.leafPartition (hL : FastPartition μ T χ L) :
    LeafPartition μ T χ L := by
  obtain ⟨W, b, hW, hb, hbχ, hs, hc⟩ := hL
  unfold Recurrent.SubordinateAt at hs
  unfold Recurrent.ContractsOnAtom at hc
  have hall := ae_all_iff.mpr fun q : {q : ℚ // b < (q : ℝ) ∧ (q : ℝ) < χ} =>
    hc q.val q.property.1 q.property.2
  obtain ⟨Y, hY, hgood⟩ := conull_points (hW.and (hs.and hall))
  refine ⟨Y, hY, fun x hx => ?_⟩
  obtain ⟨δ, hδ, hin, _⟩ := (hgood x hx).2.1
  refine ⟨⟨b, hb, hbχ, δ, hδ, fun y hy => hin y (hgood y hy).1⟩, ?_⟩
  intro a _ ha
  obtain ⟨q, hq, hqχ⟩ := exists_rat_btwn (max_lt hbχ ha)
  obtain ⟨hbq, haq⟩ := max_lt_iff.mp hq
  obtain ⟨C, r, hC, hr, hout⟩ := (hgood x hx).2.2 ⟨q, hbq, hqχ⟩
  refine ⟨r, hr, fun y hy hxy he => mem_iff_exp_bound.mpr
    ⟨q, haq, C, hC.le, Eventually.of_forall fun n => ?_⟩⟩
  rw [mul_comm (-(q : ℝ))]
  exact hout y (hgood y hy).1 hxy he n

variable [CompactSpace X]

/-- The exceptional set can be discarded once and for all. Even an atom
indexed by a centre outside the good set meets it in at most countably
many distinct values of the other label. -/
theorem LeafPartition.countable_all (hL : LeafPartition μ T χ L) (hM : LeafPartition μ T χ M) :
    ∃ Y : Set X, (∀ᵐ x ∂μ, x ∈ Y) ∧ ∀ x : X,
      (M.l '' {y | y ∈ Y ∧ L.l y = L.l x}).Countable := by
  obtain ⟨U, hU, h₁⟩ := hL
  obtain ⟨V, hV, h₂⟩ := hM
  refine ⟨U ∩ V, hU.and hV, fun x => ?_⟩
  apply countable_of_local_leaf_variable (T := T)
  intro y hy
  obtain ⟨b, hb, hbχ, δ, hδ, hin⟩ := (h₂ y hy.1.2).1
  obtain ⟨ρ, hρ, hout⟩ := (h₁ y hy.1.1).2 b hb hbχ
  have hnear (z : X) (hz : z ∈ {z | z ∈ U ∩ V ∧ L.l z = L.l x}) (hd : dist y z < ρ) :
      z ∈ leaf T b y := hout z hz.1.1 hd (hy.2.trans hz.2.symm)
  refine ⟨b, ⟨ρ, hρ, hnear⟩, min δ (ρ / 2), lt_min hδ (half_pos hρ), ?_⟩
  intro z hz htest
  have hd : dist y z ≤ min δ (ρ / 2) := by simpa [scale] using htest 0
  have hleaf := hnear z hz ((hd.trans (min_le_right _ _)).trans_lt (half_lt_self hρ))
  exact (hin z hz.1.2 hleaf fun n => (htest n).trans
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (scale_pos _ _).le)).symm

/-- Countable refinement in the form used for conditional laws. -/
theorem LeafPartition.countable (hL : LeafPartition μ T χ L) (hM : LeafPartition μ T χ M) :
    ∃ Y : Set X, (∀ᵐ x ∂μ, x ∈ Y) ∧ ∀ᵐ x ∂μ,
      (M.l '' {y | y ∈ Y ∧ L.l y = L.l x}).Countable := by
  obtain ⟨Y, hY, h⟩ := hL.countable_all hM
  exact ⟨Y, hY, ae_of_all _ h⟩

end LedrappierYoung
