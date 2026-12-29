import LedrappierYoung.RiemannianFormula
import LedrappierYoung.AmbientFormula
import Mathlib.MeasureTheory.Measure.MutuallySingular
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Entropy deficits force singular conditional measures

At each positive level the entropy and dimension bounds are equalities
simultaneously. A strict deficit leaves a set of full conditional mass
whose Hausdorff dimension is smaller than the dimension of the fast band.
Thus any nonsingular part on a positive measure set of centres forces
equality in the entropy bound. This argument also applies to replacement
partitions with the same exact conditional dimension.
-/

open MeasureTheory ErgodicTheory.Entropy ErgodicTheory.Multifractal Bundle Manifold Set
open InvariantGraphs InvariantGraphs.LedrappierYoung SmoothDynamics.Frame
open scoped ENNReal NNReal

namespace LedrappierYoung

/-- A strict upper Hausdorff dimension bound gives a full set of zero
Hausdorff measure. The infimum defining the upper dimension suffices. -/
theorem singular_of_exact_lt {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {ν : Measure X} {a : ℝ} {m : ℕ} (he : Exact ν a) (ha : 0 ≤ a) (hlt : a < m) :
    ν ⟂ₘ (μH[(m : ℝ)] : Measure X) := by
  have hd : measureDimH ν < (m : ℝ≥0∞) := by
    rw [he.2.1, ← ENNReal.ofReal_natCast, ENNReal.ofReal_lt_ofReal_iff (ha.trans_lt hlt)]
    exact hlt
  unfold measureDimH at hd
  obtain ⟨s, hs⟩ := iInf_lt_iff.mp hd
  obtain ⟨hν, hdim⟩ := iInf_lt_iff.mp hs
  rw [← ENNReal.coe_natCast] at hdim
  have hzero := hausdorffMeasure_of_dimH_lt hdim
  rw [NNReal.coe_natCast] at hzero
  exact Measure.MutuallySingular.mk hν hzero (by simp)

private theorem sum_Iic_increments {k : ℕ} (i : Fin k) (f : ℕ → ℝ) (h : f 0 = 0) :
    (∑ j ∈ Finset.Iic i, (f (j.val+1) - f j.val)) = f (i.val+1) := by
  calc
    _ = ∑ n ∈ Finset.range (i.val+1), (f (n+1) - f n) := by
      apply Finset.sum_bij (fun (j : Fin k) _ => j.val)
      · intro j hj
        have hji : j ≤ i := Finset.mem_Iic.mp hj
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le hji)
      · exact fun _ _ _ _ e => Fin.ext e
      · intro n hn
        have hn' := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
        exact ⟨⟨n, hn'.trans_lt i.isLt⟩, Finset.mem_Iic.mpr hn', rfl⟩
      · exact fun _ _ => rfl
    _ = _ := by rw [Finset.sum_range_sub, h, sub_zero]

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," X ")" => (fun x : X => TangentSpace I(d) x)

variable {d k q : ℕ} {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [ChartedSpace V(d) X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X ≃ᵐ X} {U : Set X} {lam : Fin k → ℝ}
    {W : ∀ x : X, Fin k → Submodule ℝ (TangentSpace I(d) x)}
    {L : ℕ → Label X} {δ : ℕ → ℝ} {i : Fin k} {x : X} {Q : Label X}

namespace UnstableFlag

variable (H : UnstableFlag μ T U lam W q L δ)
include H

/-- The entropy bound and equality criterion hold at every positive level. -/
theorem prefix_bound (hi : 0 < lam i) (hx : x ∈ U) :
    let m := ∑ j ∈ Finset.Iic i, Module.finrank ℝ (W x j)
    let b := ∑ j ∈ Finset.Iic i, lam j * Module.finrank ℝ (W x j)
    0 ≤ δ (i.val+1) ∧ δ (i.val+1) ≤ m ∧ flagEntropy μ T.toEquiv L (i.val+1) ≤ b ∧
      (flagEntropy μ T.toEquiv L (i.val+1) = b ↔ δ (i.val+1) = m) := by
  let D (j : Fin k) := δ (j.val+1) - δ j.val
  let M (j : Fin k) := (Module.finrank ℝ (W x j) : ℝ)
  have hp (j) (hj : j ∈ Finset.Iic i) : 0 < lam j := by
    have hji : j ≤ i := Finset.mem_Iic.mp hj
    exact (H.positive j).mpr (lt_of_le_of_lt (show j.val ≤ i.val from hji)
      ((H.positive i).mp hi))
  have hn (j) (hj : j ∈ Finset.Iic i) : 0 ≤ D j := (H.step j (hp j hj)).1
  have hle (j) (hj : j ∈ Finset.Iic i) : D j ≤ M j := (H.step j (hp j hj)).2.1 x hx
  have hmul (j) (hj : j ∈ Finset.Iic i) : lam j * D j ≤ lam j * M j :=
    mul_le_mul_of_nonneg_left (hle j hj) (hp j hj).le
  have he : flagEntropy μ T.toEquiv L (i.val+1) = ∑ j ∈ Finset.Iic i, lam j * D j := by
    rw [← sum_Iic_increments i (flagEntropy μ T.toEquiv L) rfl]
    exact Finset.sum_congr rfl fun j hj => (H.step j (hp j hj)).2.2
  dsimp only
  rw [he, ← sum_Iic_increments i δ H.zero, Nat.cast_sum]
  refine ⟨Finset.sum_nonneg hn, Finset.sum_le_sum hle, Finset.sum_le_sum hmul, ?_⟩
  refine (Finset.sum_eq_sum_iff_of_le hmul).trans
    (Iff.trans ?_ (Finset.sum_eq_sum_iff_of_le hle).symm)
  exact ⟨fun h j hj => mul_left_cancel₀ (hp j hj).ne' (h j hj),
    fun h j hj => congrArg (lam j * ·) (h j hj)⟩

/-- A dimensionally equivalent label inherits singularity at a strict deficit. -/
theorem singular_of_entropy_lt_of_exact (hi : 0 < lam i) (hx : x ∈ U)
    (hQ : ∀ᵐ y ∂μ, Exact (Q.law μ y) (δ (i.val+1)))
    (hlt : flagEntropy μ T.toEquiv L (i.val+1) <
      ∑ j ∈ Finset.Iic i, lam j * Module.finrank ℝ (W x j)) :
    ∀ᵐ y ∂μ, Q.law μ y ⟂ₘ
      (μH[((∑ j ∈ Finset.Iic i, Module.finrank ℝ (W x j) : ℕ) : ℝ)] : Measure X) := by
  obtain ⟨hn, hle, _, he⟩ := H.prefix_bound hi hx
  exact hQ.mono fun _ h => singular_of_exact_lt h hn (lt_of_le_of_ne hle (mt he.mpr hlt.ne))

/-- A strict entropy deficit forces almost sure singularity with respect
to Hausdorff measure in the full band dimension. -/
theorem singular_of_entropy_lt (hi : 0 < lam i) (hx : x ∈ U)
    (hlt : flagEntropy μ T.toEquiv L (i.val+1) <
      ∑ j ∈ Finset.Iic i, lam j * Module.finrank ℝ (W x j)) :
    ∀ᵐ y ∂μ, (L (i.val+1)).law μ y ⟂ₘ
      (μH[((∑ j ∈ Finset.Iic i, Module.finrank ℝ (W x j) : ℕ) : ℝ)] : Measure X) :=
  H.singular_of_entropy_lt_of_exact (Q := L (i.val+1)) hi hx
    (H.exact.mono fun _ h => h _ (Nat.succ_pos _) ((H.positive i).mp hi)) hlt

/-- Even a nonsingular part on a positive measure set of centres suffices. -/
theorem entropy_eq_of_not_singular (hi : 0 < lam i) (hx : x ∈ U)
    (hQ : ∀ᵐ y ∂μ, Exact (Q.law μ y) (δ (i.val+1)))
    (hpos : 0 < μ {y | ¬ Q.law μ y ⟂ₘ
      (μH[((∑ j ∈ Finset.Iic i, Module.finrank ℝ (W x j) : ℕ) : ℝ)] : Measure X)}) :
    flagEntropy μ T.toEquiv L (i.val+1) =
      ∑ j ∈ Finset.Iic i, lam j * Module.finrank ℝ (W x j) := by
  refine le_antisymm (H.prefix_bound hi hx).2.2.1 (le_of_not_gt fun hlt => ?_)
  exact hpos.ne' (ae_iff.mp (H.singular_of_entropy_lt_of_exact hi hx hQ hlt))

/-- Absolute continuity of the replacement conditional laws also forces equality. -/
theorem entropy_eq_of_ac (hi : 0 < lam i) (hx : x ∈ U)
    (hQ : ∀ᵐ y ∂μ, Exact (Q.law μ y) (δ (i.val+1)))
    (hac : ∀ᵐ y ∂μ, Q.law μ y ≪
      (μH[((∑ j ∈ Finset.Iic i, Module.finrank ℝ (W x j) : ℕ) : ℝ)] : Measure X)) :
    flagEntropy μ T.toEquiv L (i.val+1) =
      ∑ j ∈ Finset.Iic i, lam j * Module.finrank ℝ (W x j) := by
  refine le_antisymm (H.prefix_bound hi hx).2.2.1 (le_of_not_gt fun hlt => ?_)
  obtain ⟨y, ha, hs⟩ := (hac.and (H.singular_of_entropy_lt_of_exact hi hx hQ hlt)).exists
  have hp : Q.law μ y univ = 1 := by unfold Label.law; exact measure_univ
  rw [Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular ha hs] at hp
  exact zero_ne_one (show (0 : ℝ≥0∞) = 1 from hp)

private theorem endpoint_of_prefix (hlast : i.val+1 = q)
    (he : flagEntropy μ T.toEquiv L (i.val+1) =
      ∑ j ∈ Finset.Iic i, lam j * Module.finrank ℝ (W x j)) :
    ksEntropy μ T =
      ((∑ j : Fin k with 0 < lam j, lam j * Module.finrank ℝ (W x j) : ℝ) : EReal) := by
  have hs : Finset.univ.filter (fun j => 0 < lam j) = Finset.Iic i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic, H.positive, ← hlast]
    exact Nat.lt_succ_iff
  rw [← H.endpoint, ← hlast, hs, he]

/-- The last positive level recovers the full entropy formula. -/
theorem ksEntropy_eq_of_not_singular (hlast : i.val+1 = q) (hx : x ∈ U)
    (hQ : ∀ᵐ y ∂μ, Exact (Q.law μ y) (δ (i.val+1)))
    (hpos : 0 < μ {y | ¬ Q.law μ y ⟂ₘ
      (μH[((∑ j ∈ Finset.Iic i, Module.finrank ℝ (W x j) : ℕ) : ℝ)] : Measure X)}) :
    ksEntropy μ T =
      ((∑ j : Fin k with 0 < lam j, lam j * Module.finrank ℝ (W x j) : ℝ) : EReal) :=
  H.endpoint_of_prefix hlast
    (H.entropy_eq_of_not_singular ((H.positive i).mpr (by omega)) hx hQ hpos)

theorem ksEntropy_eq_of_ac (hlast : i.val+1 = q) (hx : x ∈ U)
    (hQ : ∀ᵐ y ∂μ, Exact (Q.law μ y) (δ (i.val+1)))
    (hac : ∀ᵐ y ∂μ, Q.law μ y ≪
      (μH[((∑ j ∈ Finset.Iic i, Module.finrank ℝ (W x j) : ℕ) : ℝ)] : Measure X)) :
    ksEntropy μ T =
      ((∑ j : Fin k with 0 < lam j, lam j * Module.finrank ℝ (W x j) : ℝ) : EReal) :=
  H.endpoint_of_prefix hlast (H.entropy_eq_of_ac ((H.positive i).mpr (by omega)) hx hQ hac)

end UnstableFlag

namespace RegularSplitting

variable [IsManifold I(d) 1 X] [RiemannianBundle TX(d,X)] {a : Choice d X}
    {E : Fin k → X → Submodule ℝ V(d)} {rank : Finset (Fin k) → ℕ}
    (R : RegularSplitting μ T (gen a T) U k lam E rank)

include R

omit [BorelSpace X] [CompactSpace X] [IsProbabilityMeasure μ] in
/-- On a regular band the multiplicity sum is its model dimension. -/
theorem rank_tangent_sum (hx : x ∈ U) (S : Finset (Fin k)) :
    rank S = ∑ j ∈ S, Module.finrank ℝ (tangentBand a x (E j x)) := by
  have h := R.dimension_sum hx S
  simp_rw [R.singleton_rank hx] at h
  simp only [rank_tangentBand]
  exact ((R.band S).rank x hx).symm.trans h

variable (H : UnstableFlag μ T U lam (fun z j => tangentBand a z (E j z)) q L δ)
include H

/-- Singularity in the geometric dimension of the whole fast band. -/
theorem singular_of_entropy_lt (hi : 0 < lam i) (hx : x ∈ U)
    (hlt : flagEntropy μ T.toEquiv L (i.val+1) <
      ∑ j ∈ Finset.Iic i, lam j * Module.finrank ℝ (tangentBand a x (E j x))) :
    ∀ᵐ y ∂μ, (L (i.val+1)).law μ y ⟂ₘ (μH[(rank (Finset.Iic i) : ℝ)] : Measure X) := by
  rw [R.rank_tangent_sum hx]
  exact H.singular_of_entropy_lt hi hx hlt

theorem singular_of_entropy_lt_of_exact (hi : 0 < lam i) (hx : x ∈ U)
    (hQ : ∀ᵐ y ∂μ, Exact (Q.law μ y) (δ (i.val+1)))
    (hlt : flagEntropy μ T.toEquiv L (i.val+1) <
      ∑ j ∈ Finset.Iic i, lam j * Module.finrank ℝ (tangentBand a x (E j x))) :
    ∀ᵐ y ∂μ, Q.law μ y ⟂ₘ (μH[(rank (Finset.Iic i) : ℝ)] : Measure X) := by
  rw [R.rank_tangent_sum hx]
  exact H.singular_of_entropy_lt_of_exact hi hx hQ hlt

theorem entropy_eq_of_not_singular (hi : 0 < lam i) (hx : x ∈ U)
    (hQ : ∀ᵐ y ∂μ, Exact (Q.law μ y) (δ (i.val+1)))
    (hpos : 0 < μ {y | ¬ Q.law μ y ⟂ₘ (μH[(rank (Finset.Iic i) : ℝ)] : Measure X)}) :
    flagEntropy μ T.toEquiv L (i.val+1) =
      ∑ j ∈ Finset.Iic i, lam j * Module.finrank ℝ (tangentBand a x (E j x)) := by
  rw [R.rank_tangent_sum hx] at hpos
  exact H.entropy_eq_of_not_singular hi hx hQ hpos

theorem entropy_eq_of_ac (hi : 0 < lam i) (hx : x ∈ U)
    (hQ : ∀ᵐ y ∂μ, Exact (Q.law μ y) (δ (i.val+1)))
    (hac : ∀ᵐ y ∂μ, Q.law μ y ≪ (μH[(rank (Finset.Iic i) : ℝ)] : Measure X)) :
    flagEntropy μ T.toEquiv L (i.val+1) =
      ∑ j ∈ Finset.Iic i, lam j * Module.finrank ℝ (tangentBand a x (E j x)) := by
  rw [R.rank_tangent_sum hx] at hac
  exact H.entropy_eq_of_ac hi hx hQ hac

theorem ksEntropy_eq_of_not_singular (hlast : i.val+1 = q) (hx : x ∈ U)
    (hQ : ∀ᵐ y ∂μ, Exact (Q.law μ y) (δ (i.val+1)))
    (hpos : 0 < μ {y | ¬ Q.law μ y ⟂ₘ (μH[(rank (Finset.Iic i) : ℝ)] : Measure X)}) :
    ksEntropy μ T = ((∑ j : Fin k with 0 < lam j,
      lam j * Module.finrank ℝ (tangentBand a x (E j x)) : ℝ) : EReal) := by
  rw [R.rank_tangent_sum hx] at hpos
  exact H.ksEntropy_eq_of_not_singular hlast hx hQ hpos

theorem ksEntropy_eq_of_ac (hlast : i.val+1 = q) (hx : x ∈ U)
    (hQ : ∀ᵐ y ∂μ, Exact (Q.law μ y) (δ (i.val+1)))
    (hac : ∀ᵐ y ∂μ, Q.law μ y ≪ (μH[(rank (Finset.Iic i) : ℝ)] : Measure X)) :
    ksEntropy μ T = ((∑ j : Fin k with 0 < lam j,
      lam j * Module.finrank ℝ (tangentBand a x (E j x)) : ℝ) : EReal) := by
  rw [R.rank_tangent_sum hx] at hac
  exact H.ksEntropy_eq_of_ac hlast hx hQ hac

end RegularSplitting

end LedrappierYoung
