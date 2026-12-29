import LedrappierYoung.SmoothAtom

/-!
# Changing partitions using only the local plaque descriptions

A disk of one partition captures a sufficiently fast disk of the other.
The choices in the two directions can be different. No common coding,
global refinement or increasing property is needed.
-/

open MeasureTheory Metric Set Filter InvariantGraphs InvariantGraphs.LedrappierYoung
open Manifold
open scoped Topology

namespace LedrappierYoung.SmoothAtom

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))

variable {d : ℕ} {X : Type} [MetricSpace X] [MeasurableSpace X]
    [ChartedSpace V(d) X] [IsManifold I(d) 1 X]
    {T : X ≃ X} {Y Z : Set X} {L Q : Label X} {χ : ℝ}
    {W : ∀ x : X, Submodule ℝ (TangentSpace I(d) x)} {x : X}

private theorem inclusion (hl : SmoothAtom T Y L χ W x) (hq : SmoothAtom T Z Q χ W x) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ y ∈ Y ∩ Z, dist x y < ρ → Q.l x = Q.l y → L.l x = L.l y := by
  obtain ⟨_, _, a, _, _, _, ⟨v, _, hv, hcap⟩, ha, he⟩ :=
    hl (χ - 1) (sub_lt_self _ zero_lt_one)
  obtain ⟨t, _, b, ht, _, hj, _, hb, he'⟩ := hq v hv
  obtain ⟨C, hC, htrack⟩ := hj.tracking
  obtain ⟨s, hs, hnear⟩ := Metric.mem_nhds_iff.mp (hcap C hC)
  refine ⟨min a (min b s), lt_min ha (lt_min hb hs), fun y hy hdist hxy => ?_⟩
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hdist
  obtain ⟨h₃, h₄⟩ := lt_min_iff.mp h₂
  refine (he _ hy.1 h₁).mpr (hnear (show y ∈ ball x s by rwa [mem_ball, dist_comm]) ?_)
  obtain ⟨u, hu, rfl⟩ := (he' _ hy.2 h₃).mp hxy
  intro n
  refine (htrack u hu n).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le)
  exact mul_le_mul_of_nonneg_left (neg_le_neg (max_lt_iff.mp ht).2.le) (Nat.cast_nonneg _)

/-- Two labels with these local plaque descriptions have the same germ
on the intersection of their comparison sets. -/
theorem agree (hl : SmoothAtom T Y L χ W x) (hq : SmoothAtom T Z Q χ W x) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ y ∈ Y ∩ Z, dist x y < ρ → (L.l x = L.l y ↔ Q.l x = Q.l y) := by
  obtain ⟨a, ha, h⟩ := hl.inclusion hq
  obtain ⟨b, hb, h'⟩ := hq.inclusion hl
  refine ⟨min a b, lt_min ha hb, fun y hy hxy => ?_⟩
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hxy
  exact ⟨h' y ⟨hy.2, hy.1⟩ h₂, h y hy h₁⟩

variable [CompactSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- The new partition may be given directly by local plaques. -/
theorem exact_dimension (hY : ∀ᵐ x ∂μ, x ∈ Y) (hZ : ∀ᵐ x ∂μ, x ∈ Z)
    (hl : ∀ᵐ x ∂μ, SmoothAtom T Y L χ W x) (hq : ∀ᵐ x ∂μ, SmoothAtom T Z Q χ W x)
    {δ : ℝ} (hd : ∀ᵐ x ∂μ, Exact (L.law μ x) δ) : ∀ᵐ x ∂μ, Exact (Q.law μ x) δ :=
  local_dimension_transfer (W := Y ∩ Z) (hY.and hZ)
    ((hl.and hq).mono fun _ hx => hx.1.agree hx.2) hd

end LedrappierYoung.SmoothAtom
