import LedrappierYoung.LeafGeometry
import LedrappierYoung.GlobalAtom
import LedrappierYoung.LeafInvariance

/-!
# Subordination to a smooth strong leaf

Both the atom and the neighbourhood are taken relative to a common
conull set. An atom may contain distant pieces of its strong leaf.
Only one smooth plaque through the centre is needed to test interior.
-/

noncomputable section

open Metric Filter Set MeasureTheory MeasurableSpace ErgodicTheory Manifold Bundle
open InvariantGraphs InvariantGraphs.LedrappierYoung SmoothDynamics.FastLeaves
open scoped Topology

namespace LedrappierYoung

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," X ")" => (fun x : X => TangentSpace I(d) x)

variable {d k : ℕ} {X : Type} [MetricSpace X] [MeasurableSpace X]
    [ChartedSpace V(d) X] [IsManifold I(d) 1 X]
    {μ : Measure X} {T : X ≃ X} {lam : Fin k → ℝ} {i : Fin k}
    {W : ∀ x : X, Submodule ℝ (TangentSpace I(d) x)} {L : Label X}

/-- A whole atom lies in the strong leaf and contains a neighbourhood
of its centre in one smooth leaf chart. There is no bound on the
contraction prefactor of the other points of the atom. -/
def StronglySubordinate (μ : Measure X) (T : X ≃ X) (lam : Fin k → ℝ) (i : Fin k)
    (W : ∀ x : X, Submodule ℝ (TangentSpace I(d) x)) (L : Label X) : Prop :=
  ∃ Y : Set X, (∀ᵐ x ∂μ, x ∈ Y) ∧ ∀ x ∈ Y,
    (∀ y ∈ Y, L.l x = L.l y → y ∈ strongLeaf T (lam i) x) ∧
    ∃ t, InGap lam i t ∧ ∃ j : V(Module.finrank ℝ (W x)) → X,
      SmoothPlaque T W x t j ∧ ∀ᶠ u in 𝓝 0, j u ∈ Y → L.l x = L.l (j u)

theorem StronglySubordinate.all_charts (h : StronglySubordinate μ T lam i W L)
    (hg : ∀ᵐ x ∂μ, LeafGeometry T lam i W x) :
    ∃ Y : Set X, (∀ᵐ x ∂μ, x ∈ Y) ∧ ∀ x ∈ Y,
      (∀ y ∈ Y, L.l x = L.l y → y ∈ strongLeaf T (lam i) x) ∧
      ∀ t, InGap lam i t → ∀ j : V(Module.finrank ℝ (W x)) → X,
        SmoothPlaque T W x t j → ∀ᶠ u in 𝓝 0, j u ∈ Y → L.l x = L.l (j u) := by
  obtain ⟨Y, hY, h₁⟩ := h
  obtain ⟨Z, hZ, h₂⟩ := conull_points hg
  refine ⟨Y ∩ Z, hY.and hZ, fun x hx => ⟨fun y hy => (h₁ x hx.1).1 y hy.1, ?_⟩⟩
  obtain ⟨s, hs, f, hf, he⟩ := (h₁ x hx.1).2
  intro t ht j hj
  have hnear := (h₂ x hx.2).eventually hs hf ht hj (p := fun y => y ∈ Y → L.l x = L.l y) he
  exact hnear.mono fun _ hu hy => hu hy.1

/-- Convert the geometric neighbourhood into a weighted orbit test.
Only the plaque germ is used. -/
theorem StronglySubordinate.leafPartition (h : StronglySubordinate μ T lam i W L)
    (hg : ∀ᵐ x ∂μ, LeafGeometry T lam i W x) : LeafPartition μ T (lam i) L := by
  obtain ⟨Y, hY, h₁⟩ := h
  obtain ⟨Z, hZ, h₂⟩ := conull_points hg
  refine ⟨Y ∩ Z, hY.and hZ, fun x hx => ?_⟩
  obtain ⟨hsub, t, ht, j, hj, he⟩ := h₁ x hx.1
  have hc := (h₂ x hx.2).captures ht hj ht 1 zero_lt_one
  obtain ⟨r, hr, hnear⟩ := Metric.mem_nhds_iff.mp (hc.and (hj.lift_near_centre he))
  refine ⟨⟨t, ht.1, ht.2.1, min 1 (r / 2), lt_min zero_lt_one (half_pos hr), ?_⟩,
    fun a ha ha' => ⟨1, zero_lt_one, fun y hy _ hl => hsub y hy.1 hl a ha ha'⟩⟩
  intro y hy _ hxy
  have hd : dist x y ≤ min 1 (r / 2) := by simpa [scale] using hxy 0
  have hyb : y ∈ ball x r := mem_ball.mpr (by
    rw [dist_comm]
    exact (hd.trans (min_le_right _ _)).trans_lt (half_lt_self hr))
  obtain ⟨hcap, hlift⟩ := hnear hyb
  obtain ⟨u, hu, rfl⟩ := hcap fun n => (hxy n).trans
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (scale_pos _ _).le)
  exact hlift u hu rfl hy.1

variable [BorelSpace X] [CompactSpace X] [IsProbabilityMeasure μ]

theorem FastPartition.stronglySubordinate (h : FastPartition μ T (lam i) L)
    (ht : MeasurePreserving T.symm μ μ) (hi : Continuous T.symm)
    (hinc : L.alg ≤ MeasurableSpace.comap T L.alg)
    (hgap : ∃ b, InGap lam i b)
    {Z : Set X} (hZ : ∀ᵐ x ∂μ, x ∈ Z)
    (hs : ∀ x ∈ Z, SmoothAtom T Z L (lam i) W x) :
    StronglySubordinate μ T lam i W L := by
  obtain ⟨Y, hY, hleaf⟩ := h.global_leaf ht hi hinc
  obtain ⟨b, hb⟩ := hgap
  refine ⟨Y ∩ Z, hY.and hZ, fun x hx => ⟨fun y hy => hleaf x hx.1 y hy.1, ?_⟩⟩
  obtain ⟨t, j, ρ, ht', htχ, hj, _, hρ, he⟩ := hs x hx.2 b hb.2.1
  obtain ⟨ht₀, hbt⟩ := max_lt_iff.mp ht'
  refine ⟨t, ⟨ht₀, htχ, fun l hl => (hb.2.2 l hl).trans hbt⟩, j, hj, ?_⟩
  filter_upwards [hj.tendsto_centre.eventually (ball_mem_nhds x hρ),
    ball_mem_nhds (0 : V(Module.finrank ℝ (W x))) zero_lt_one] with u hu huv hy
  exact (he _ hy.2 (by rwa [dist_comm, ← mem_ball])).mpr
    ⟨u, by simpa using (mem_ball.mp huv).le, rfl⟩

/-- A subordinate partition generates even if it is not increasing. -/
theorem StronglySubordinate.generating
    (h : StronglySubordinate μ T lam i W L) (ht : MeasurePreserving T μ μ)
    (hi : Measurable T.symm) :
    ‹MeasurableSpace X› ≤ eventuallyMeasurableSpace
      (⨆ n : ℕ, L.alg.comap (T^[n])) (ae μ) := by
  obtain ⟨Y, hY, h₁⟩ := h
  refine generating_of_fast_fibres (L := L) ht hi hY ?_
  filter_upwards [hY] with x hx y hy he
  obtain ⟨t, ht, _⟩ := (h₁ x hx).2
  exact ⟨t, ht.1, (h₁ x hx).1 y hy he _ ht.1 ht.2.1⟩

end LedrappierYoung
