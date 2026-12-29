import LedrappierYoung.EntropyEquality

/-!
# Absolute continuity along the unstable foliation

This condition is independent of choices of flags or frames. It tests
every subordinate partition at the smallest positive derivative rate.
With no positive rate the test is vacuous, and Ruelle's bound is zero.
-/

open MeasureTheory ProbabilityTheory ErgodicTheory ErgodicTheory.Entropy Manifold Bundle Set Filter
open InvariantGraphs SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open scoped ENNReal

namespace LedrappierYoung

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," X ")" => (fun x : X => TangentSpace I(d) x)

variable {d k q : ℕ} {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [ChartedSpace V(d) X] [IsManifold I(d) 1 X] [RiemannianBundle TX(d,X)]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X} {U : Set X} {lam : Fin k → ℝ}
    {W : ∀ x : X, Fin k → Submodule ℝ (TangentSpace I(d) x)}
    {L : ℕ → Label X} {δ : ℕ → ℝ} {i : Fin k} {x : X}

def LeastPositive (d : ℕ) {X : Type} [MetricSpace X] [MeasurableSpace X]
    [ChartedSpace V(d) X] [RiemannianBundle TX(d,X)]
    (μ : Measure X) (T : X ≃ᵐ X) (χ : ℝ) : Prop :=
  ∀ᵐ x ∂μ, IsLeast {a | 0 < a ∧ ∃ v : TangentSpace I(d) x, v ≠ 0 ∧
    HasRate (tangentNorm d T x v) a} χ

def UnstableAC (d : ℕ) {X : Type} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [CompactSpace X] [ChartedSpace V(d) X] [RiemannianBundle TX(d,X)]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X) : Prop :=
  ∀ χ : ℝ, LeastPositive d μ T χ → ∀ Q : Label X, LeafPartition μ T.toEquiv χ Q →
    ∀ᵐ y ∂μ, ∃ m : ℕ, dimH (strongLeaf T.toEquiv χ y) = m ∧
      Q.law μ y ≪ (μH[(m : ℝ)] : Measure X)

namespace VolumeFlag

variable (H : VolumeFlag μ T U lam W q L δ)
include H

theorem least_positive (hlast : i.val+1 = q) : LeastPositive d μ T (lam i) := by
  filter_upwards [H.spectrum.full] with y hy
  have hr := H.spectrum.rates y hy
  obtain ⟨v, hv, h, _⟩ := hr.realized i
  refine ⟨⟨(H.flag.positive i).mpr (by omega), v, hv, h⟩, ?_⟩
  rintro c ⟨hc, u, hu, h'⟩
  obtain ⟨j, hj⟩ := hr.forward u hu
  have he : c = lam j := tendsto_nhds_unique h'.2 hj.2
  subst c
  have hh := (H.flag.positive j).mp hc
  exact H.spectrum.decreasing.antitone (show j ≤ i by omega)

theorem unstableAC_iff (hlast : i.val+1 = q) (hx : x ∈ U) :
    UnstableAC d μ T ↔
      ∀ᵐ y ∂μ, (L (i.val+1)).law μ y ≪
        (μH[(Module.finrank ℝ (⨆ j ∈ Finset.Iic i, W x j : Submodule ℝ (TangentSpace I(d) x)) : ℝ)] : Measure X) := by
  have hi := (H.flag.positive i).mpr (by omega)
  have hl := (H.flag.intrinsic i hi).1.leafPartition
  obtain ⟨K, _, hK⟩ := ((H.levels i hi).2 x hx).1
  constructor
  · intro h
    filter_upwards [h _ (H.least_positive hlast) _ hl, hK] with y hy hk
    obtain ⟨m, hm, ha⟩ := hy
    have he : m = Module.finrank ℝ (⨆ j ∈ Finset.Iic i, W x j : Submodule ℝ (TangentSpace I(d) x)) :=
      Nat.cast_injective (R := ℝ≥0∞) (hm.symm.trans hk.2.2.2)
    rwa [← he]
  · intro h χ hχ Q hQ
    obtain ⟨_, h₁, h₂⟩ := (hχ.and (H.least_positive hlast)).exists
    have he := h₁.unique h₂
    subst χ
    filter_upwards [(hl.ac_iff hQ _).mp h, hK] with y hy hk using ⟨_, hk.2.2.2, hy⟩

theorem pesin_iff (hx : x ∈ U) :
    ksEntropy μ T = ((∑ j : Fin k with 0 < lam j,
      lam j * Module.finrank ℝ (W x j) : ℝ) : EReal) ↔ UnstableAC d μ T := by
  by_cases hq : q = 0
  · have hn (j : Fin k) : ¬ 0 < lam j := by rw [H.flag.positive, hq]; simp
    have he : ksEntropy μ T = 0 := by rw [H.flag.total]; simp [hn]
    refine iff_of_true (by simp [he, hn]) ?_
    intro χ hχ
    obtain ⟨y, hy, h⟩ := (H.spectrum.full.and hχ).exists
    obtain ⟨hpos, v, hv, hvχ⟩ := h.1
    obtain ⟨j, hj⟩ := (H.spectrum.rates y hy).forward v hv
    exact (hn j (hpos.trans_eq (tendsto_nhds_unique hvχ.2 hj.2))).elim
  · have hlen := H.flag.length
    let i : Fin k := ⟨q-1, by omega⟩
    have hlast : i.val+1 = q := by dsimp [i]; omega
    have hi := (H.flag.positive i).mpr (by omega)
    exact (H.pesin_iff_ac hlast hx (H.levels i hi).1).trans (H.unstableAC_iff hlast hx).symm

end VolumeFlag
end LedrappierYoung
