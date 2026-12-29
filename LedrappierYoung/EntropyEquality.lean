import LedrappierYoung.VolumeFlag
import LedrappierYoung.PlaqueNullSets

/-!
# The entropy formula and absolute continuity in leaf coordinates

The final positive level gives the entropy formula with full Lyapunov
multiplicities. The test can be made on any subordinate partition, even
one which is not increasing.
-/

open MeasureTheory ProbabilityTheory ErgodicTheory ErgodicTheory.Entropy Bundle Manifold Set Filter
open InvariantGraphs SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalTower
open scoped ENNReal

namespace LedrappierYoung

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," X ")" => (fun x : X => TangentSpace I(d) x)

variable {d k q : ℕ} {X : Type} [MetricSpace X] [mX : MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [ChartedSpace V(d) X] [IsManifold I(d) 1 X] [RiemannianBundle TX(d,X)]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X} {U : Set X} {lam : Fin k → ℝ}
    {W : ∀ x : X, Fin k → Submodule ℝ (TangentSpace I(d) x)}
    {L : ℕ → Label X} {δ : ℕ → ℝ} {i : Fin k} {Q : Label X}
variable {x : X}
local notation "F(" i ")" => (fun y => ⨆ l ∈ Finset.Iic i, W y l)

omit [RiemannianBundle TX(d,X)] in
theorem StronglySubordinate.support (hQ : StronglySubordinate μ T.toEquiv lam i F(i) Q) :
    ∀ᵐ y ∂μ, ∀ᵐ z ∂Q.law μ y, z ∈ strongLeaf T.toEquiv (lam i) y := by
  obtain ⟨Y, hY, hs⟩ := hQ
  filter_upwards [hY, ae_ae_condExpKernel Q.le hY, ae_same_label (μ := μ) Q.meas]
    with y hy hfull he
  filter_upwards [hfull, he] with z hz he' using (hs y hy).1 z hz he'.symm

namespace VolumeFlag

variable (H : VolumeFlag μ T U lam W q L δ)
include H

theorem coordinate_criterion (hi : 0 < lam i) (hx : x ∈ U)
    (hQ : StronglySubordinate μ T.toEquiv lam i F(i) Q) :
    let m := Module.finrank ℝ (F(i) x)
    (∀ᵐ y ∂μ, Q.law μ y ≪ (μH[(m : ℝ)] : Measure X)) ↔
      ∀ᵐ y ∂μ, ∀ t, InGap lam i t → ∀ j : V(m) → X,
        SmoothPlaque T.toEquiv F(i) y t j → PlaqueAC (Q.law μ y) j := by
  intro m
  obtain ⟨Y, _, hY, hu, _, h⟩ := H.regular
  obtain ⟨v, hv⟩ := exists_inGap H.spectrum.decreasing hi
  have heq (y : X) (hy : y ∈ Y) : DiskExhaustion T.toEquiv lam i F(i) y m v := by
    unfold m
    rw [H.spectrum.ranks x hx y (hu hy)]
    exact (h i hi y hy).2.2 v hv
  constructor
  · intro ha
    filter_upwards [ha, hY, hQ.support] with y hy hy' hs using ((heq y hy').ac_iff hs).mp hy
  · intro ha
    filter_upwards [ha, hY, hQ.support] with y hy hy' hs using ((heq y hy').ac_iff hs).mpr hy

theorem full_dimension_iff_ac (hi : 0 < lam i) (hx : x ∈ U)
    (hQ : StronglySubordinate μ T.toEquiv lam i F(i) Q) :
    δ (i.val+1) = Module.finrank ℝ (F(i) x) ↔
      ∀ᵐ y ∂μ, Q.law μ y ≪ (μH[(Module.finrank ℝ (F(i) x) : ℝ)] : Measure X) := by
  obtain ⟨_, _, he, h⟩ := (H.levels i hi).2 x hx
  exact he.symm.trans (h Q hQ).2.2.1

/-- The last positive exponent is indexed by i, and the corresponding
flag level is i+1. Neutral exponents are permitted. -/
theorem pesin_iff_ac (hlast : i.val+1 = q) (hx : x ∈ U)
    (hQ : StronglySubordinate μ T.toEquiv lam i F(i) Q) :
    ksEntropy μ T = ((∑ j : Fin k with 0 < lam j,
      lam j * Module.finrank ℝ (W x j) : ℝ) : EReal) ↔
      ∀ᵐ y ∂μ, Q.law μ y ≪ (μH[(Module.finrank ℝ (F(i) x) : ℝ)] : Measure X) := by
  have hi := (H.flag.positive i).mpr (by omega)
  have hset : Finset.univ.filter (fun j => 0 < lam j) = Finset.Iic i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, H.flag.positive, Finset.mem_Iic,
      Fin.le_def]
    omega
  have h := (H.flag.ruelle x hx).2
  rw [hset, ← hlast] at h
  rw [hset]
  exact h.trans (H.full_dimension_iff_ac hi hx hQ)

theorem pesin_iff_plaque_ac (hlast : i.val+1 = q) (hx : x ∈ U)
    (hQ : StronglySubordinate μ T.toEquiv lam i F(i) Q) :
    ksEntropy μ T = ((∑ j : Fin k with 0 < lam j,
      lam j * Module.finrank ℝ (W x j) : ℝ) : EReal) ↔
      ∀ᵐ y ∂μ, ∀ t, InGap lam i t → ∀ j : V(Module.finrank ℝ (F(i) x)) → X,
        SmoothPlaque T.toEquiv F(i) y t j → PlaqueAC (Q.law μ y) j :=
  (H.pesin_iff_ac hlast hx hQ).trans (H.coordinate_criterion ((H.flag.positive i).mpr
    (by omega)) hx hQ)

end VolumeFlag
end LedrappierYoung
