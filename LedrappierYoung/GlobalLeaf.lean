import LedrappierYoung.DiskExhaustion
import LedrappierYoung.TangentFormula

/-!
# Global strong manifolds as increasing unions of smooth plaques

The conull set works simultaneously for every prescribed lower rate
in the gap. No regularity assumption is placed on the other points.
-/

noncomputable section

open Metric Filter MeasureTheory ErgodicTheory Manifold Bundle Set SmoothDynamics.Frame
open scoped Topology Matrix.Norms.L2Operator

namespace LedrappierYoung

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," X ")" => (fun x : X => TangentSpace I(d) x)

variable {d k : ℕ} {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [ChartedSpace V(d) X] [IsManifold I(d) 1 X] [RiemannianBundle TX(d,X)]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X}
    {a : Choice d X} {O : X → Set X} {B : ℝ} {U : Set X} {lam : Fin k → ℝ}
    {E : Fin k → X → Submodule ℝ V(d)} {rank : Finset (Fin k) → ℕ}

namespace RegularSplitting

variable (R : RegularSplitting μ T (gen a T) U k lam E rank)
    (P : MetricPatches a O B) (ht : Ergodic T μ)
    (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    {α : ℝ} (hh : ChartHolder d T.symm α)

include R P ht hf hi hh

theorem disks_on_tail (i : Fin k) {t v : ℝ} (htg : InGap lam i t)
    (htv : t < v) (hv : v < lam i) :
    ∀ᵐ x ∂μ, ∀ N : ℕ, ∃ j : V(rank (Finset.Iic i)) → X,
      SmoothPlaque T.toEquiv (fun z => ⨆ l ∈ Finset.Iic i, tangentBand a z (E l z)) x t j ∧
      Prod.mk x ⁻¹' tailSection T.toEquiv v N ⊆ j '' ball 0 1 := by
  obtain ⟨r, hr, hrt⟩ := htg.lower
  obtain ⟨ρ, hρ, hd⟩ := R.smooth_disk_radius P ht hf hi hh i hr.2.2 (max_lt htg.1 hrt) htv hv
  obtain ⟨_, _, hL, hM⟩ := R.lipschitz_both P hf hi hh
  refine disk_covers_tail (T := T.toEquiv) (ht.toMeasurePreserving.symm T) hf hL hM ?_
    hρ (htg.1.trans htv) hd
  filter_upwards [R.full] with z hz
  simp only [Submodule.map_iSup]
  exact iSup_congr fun j => iSup_congr fun _ => (R.tangent_spectrum hf hi).equivariant z hz j

theorem global_disks (i : Fin k) :
    ∀ᵐ x ∂μ, ∀ b : ℝ, InGap lam i b →
      DiskExhaustion T.toEquiv lam i (fun z => ⨆ l ∈ Finset.Iic i, tangentBand a z (E l z))
        x (rank (Finset.Iic i)) b := by
  have hall := ae_all_iff.mpr fun p : {p : ℚ × ℚ //
      InGap lam i p.1 ∧ (p.1 : ℝ) < p.2 ∧ (p.2 : ℝ) < lam i} =>
    R.disks_on_tail P ht hf hi hh i p.property.1 p.property.2.1 p.property.2.2
  filter_upwards [hall, R.leaf_geometry P ht hf hi hh i] with x hx hg b hb
  apply hg.exhaust hb
  intro v hbv hv N
  obtain ⟨t, ht', htv⟩ := exists_rat_btwn hbv
  obtain ⟨u, htu, huv⟩ := exists_rat_btwn htv
  have htg : InGap lam i t :=
    ⟨hb.1.trans ht', htv.trans hv, fun l hl => (hb.2.2 l hl).trans ht'⟩
  obtain ⟨j, hj, hsub⟩ := hx ⟨(t, u), htg, htu, huv.trans hv⟩ N
  refine ⟨j, ⟨t, htg, ht', hj⟩, Subset.trans ?_ hsub⟩
  intro y hy n hn
  exact (hy n hn).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (neg_le_neg huv.le) (Nat.cast_nonneg _)))

end RegularSplitting
end LedrappierYoung
