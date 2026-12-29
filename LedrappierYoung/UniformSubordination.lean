import LedrappierYoung.RegularSplitting
import LedrappierYoung.AdaptiveFormula
import LedrappierYoung.PastCover
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated

/-!
# Uniform radii for subordinate labels

Code the labels by countably many binary coordinates. Inside each cylinder
of this code, closed sets exhaust a conull part of the cylinder. Projecting
closed tracking conditions on these pieces gives measurable tests for a
uniform radius, with a common exceptional set for the second point.
-/

open ErgodicTheory MeasureTheory Filter Set InvariantGraphs SmoothDynamics.FastLeaves

namespace LedrappierYoung

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]

private theorem closed_inner_cover {U : Set X} (hU : MeasurableSet U) :
    ∃ K : ℕ → Set X, (∀ n, IsClosed (K n)) ∧ (∀ n, K n ⊆ U) ∧
      ∀ᵐ y ∂μ, y ∈ U → ∃ n, y ∈ K n := by
  choose K hsub hc hm using fun n : ℕ => hU.exists_isClosed_sdiff_lt (measure_ne_top μ _)
    (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top n))
  refine ⟨K, hc, hsub, ?_⟩
  have hz : μ (U \ ⋃ n, K n) = 0 := by
    apply nonpos_iff_eq_zero.mp
    apply ge_of_tendsto ENNReal.tendsto_inv_nat_nhds_zero
    exact Eventually.of_forall fun n =>
      (measure_mono (sdiff_subset_sdiff_right (subset_iUnion K n))).trans (hm n).le
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with y hy hyU
  exact mem_iUnion.mp (Classical.byContradiction fun h => hy ⟨hyU, h⟩)

variable [CompactSpace X] {T : X ≃ᵐ X} {L : Label X} {W : Set X} {b v : ℝ}

/-- On a positive-measure subset of any prescribed positive-measure block,
the same backward tracking radius at speed `v` implies equality of labels
against every point of a fixed invariant conull subset of `W`. -/
theorem Recurrent.SubordinateAt.uniform_block (hs : Recurrent.SubordinateAt μ T.toEquiv W L b)
    (ht : MeasurePreserving T μ μ) (hi : Continuous T.symm) (hw : ∀ᵐ x ∂μ, x ∈ W)
    (hv : b < v) :
    ∃ Y : Set X, MeasurableSet Y ∧ (∀ᵐ x ∂μ, x ∈ Y) ∧ Y ⊆ W ∧ (∀ x, T x ∈ Y ↔ x ∈ Y) ∧
    ∀ B : Set X, MeasurableSet B → 0 < μ B →
      ∃ (B' : Set X) (δ : ℝ), MeasurableSet B' ∧ 0 < μ B' ∧ B' ⊆ B ∩ Y ∧ 0 < δ ∧
      ∀ x ∈ B', ∀ y ∈ Y,
        (∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] y) ≤ δ * scale (-v) n) →
        L.l x = L.l y := by
  obtain ⟨U, hmU, hu, hU⟩ := exists_measurable_conull_of_ae _ hw
  have hu' : ∀ᵐ x ∂μ, x ∈ U := ae_iff.mpr hu
  obtain ⟨f, hf, hinj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated L.Y
  let D (i : ℕ × Bool) : Set X := {x | f (L.l x) i.1 = i.2}
  have hmD (i : ℕ × Bool) : MeasurableSet (D i) := by
    have hm : Measurable (fun x => f (L.l x) i.1) := measurable_pi_iff.mp (hf.comp L.meas) i.1
    exact hm (measurableSet_singleton i.2)
  choose K hc hsub hcov using fun i : ℕ × Bool =>
    closed_inner_cover (μ := μ) (hmU.inter (hmD i))
  obtain ⟨Z, hmZ, hz, hZ⟩ :=
    exists_measurable_conull_of_ae _ (hu'.and (ae_all_iff.mpr hcov))
  obtain ⟨Y, hmY, hY, hYZ, hI⟩ := invariant_core (T := T.toEquiv)
    ht (ht.symm T) hmZ (ae_iff.mpr hz)
  have hYU : Y ⊆ U := fun x hx => (hZ x (hYZ hx)).1
  let r (k : ℕ) := 1 / ((k : ℝ) + 1)
  have hr (k : ℕ) : 0 < r k := by unfold r; positivity
  let A (k : ℕ) : Set (X × X) := {p | ∀ n : ℕ,
    dist (T.symm^[n] p.1) (T.symm^[n] p.2) ≤ r k * scale (-v) n}
  have hA (k : ℕ) : IsClosed (A k) := by
    simp only [A, ofPred_forall]
    exact isClosed_iInter fun n => isClosed_le
      (((hi.iterate n).comp continuous_fst).dist ((hi.iterate n).comp continuous_snd))
      continuous_const
  -- A tracked point in a closed cylinder piece forces the same bit at the centre.
  let P (k : ℕ) (i : ℕ × Bool) (j : ℕ) := Prod.fst '' (A k ∩ Prod.snd ⁻¹' K i j)
  have hP (k : ℕ) (i : ℕ × Bool) (j : ℕ) : MeasurableSet (P k i j) :=
    (((hA k).inter ((hc i j).preimage continuous_snd)).isCompact.image
      continuous_fst).isClosed.measurableSet
  let G (k : ℕ) := ⋂ i, ⋂ j, D i ∪ (P k i j)ᶜ
  have hG (k : ℕ) : MeasurableSet (G k) :=
    MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      (hmD i).union (hP k i j).compl
  have hg : ∀ᵐ x ∂μ, ∃ k, x ∈ G k := by
    filter_upwards [hs] with x hx
    obtain ⟨δ, hδ, hloc, _⟩ := hx
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    refine ⟨k, mem_iInter.mpr fun i => mem_iInter.mpr fun j => ?_⟩
    by_cases hxP : x ∈ P k i j
    · left
      obtain ⟨p, ⟨hp, hq⟩, rfl⟩ := hxP
      have hy : p.2 ∈ U ∩ D i := hsub i j hq
      have hd : ∀ n : ℕ, dist (T.symm^[n] p.1) (T.symm^[n] p.2) ≤ r k * scale (-v) n := hp
      have hleaf : p.2 ∈ leaf T.toEquiv b p.1 := by
        refine mem_iff_exp_bound.mpr ⟨v, hv, r k, (hr k).le, Eventually.of_forall fun n => ?_⟩
        rw [mul_comm (-v)]
        exact hd n
      have he : L.l p.1 = L.l p.2 := by
        refine hloc p.2 (hU p.2 hy.1) hleaf fun n => (hd n).trans ?_
        exact mul_le_mul hk.le (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (neg_le_neg hv.le) (Nat.cast_nonneg n)))
          (scale_pos (-v) n).le hδ.le
      change f (L.l p.1) i.1 = i.2
      rw [he]
      exact hy.2
    · exact Or.inr hxP
  refine ⟨Y, hmY, hY, fun x hx => hU x (hYU hx), hI, ?_⟩
  intro B hB hpos
  have hp : ∃ k, 0 < μ ((B ∩ Y) ∩ G k) := by
    by_contra hn
    have haa : ∀ᵐ x ∂μ, ∀ k, x ∉ (B ∩ Y) ∩ G k :=
      ae_all_iff.mpr fun k => measure_eq_zero_iff_ae_notMem.mp
        (nonpos_iff_eq_zero.mp (not_lt.mp fun hh => hn ⟨k, hh⟩))
    apply hpos.ne'
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hY, hg, haa] with x hxY hxg ha hxB
    obtain ⟨k, hk⟩ := hxg
    exact ha k ⟨⟨hxB, hxY⟩, hk⟩
  obtain ⟨k, hk⟩ := hp
  refine ⟨(B ∩ Y) ∩ G k, r k, (hB.inter hmY).inter (hG k), hk, inter_subset_left, hr k, ?_⟩
  intro x hx y hy hd
  apply hinj
  funext m
  let i : ℕ × Bool := (m, f (L.l y) m)
  obtain ⟨j, hj⟩ := (hZ y (hYZ hy)).2 i ⟨hYU hy, rfl⟩
  have hmem : x ∈ D i ∪ (P k i j)ᶜ := mem_iInter.mp (mem_iInter.mp hx.2 i) j
  rcases hmem with h | h
  · exact h
  · exact (h ⟨(x, y), ⟨hd, hj⟩, rfl⟩).elim

end LedrappierYoung
