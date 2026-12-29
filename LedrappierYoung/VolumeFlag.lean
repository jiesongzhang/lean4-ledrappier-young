import LedrappierYoung.BandSaturation

/-!
# Partial entropy, dimension and absolute continuity on one flag

All Lyapunov spaces, leaves and partial entropies refer to the same
spectrum. The test for equality uses ambient Hausdorff measure in the
dimension of the leaf and any subordinate partition at the given level.
-/

noncomputable section

open MeasureTheory ProbabilityTheory ErgodicTheory ErgodicTheory.Entropy Bundle Manifold Set Filter
open InvariantGraphs InvariantGraphs.LedrappierYoung SmoothDynamics.Frame
open scoped Matrix.Norms.L2Operator ENNReal

namespace LedrappierYoung

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," X ")" => (fun x : X => TangentSpace I(d) x)

variable {d k q : ℕ} {X : Type} [MetricSpace X] [mX : MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [ChartedSpace V(d) X] [IsManifold I(d) 1 X] [RiemannianBundle TX(d,X)]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X} {U : Set X} {lam : Fin k → ℝ}
    {W : ∀ x : X, Fin k → Submodule ℝ (TangentSpace I(d) x)}
    {L : ℕ → Label X} {δ : ℕ → ℝ} {i : Fin k} {Q : Label X}

/-- A full-dimensional conditional is absolutely continuous. Below
full dimension it is singular. Both assertions apply at each level. -/
def VolumeLevel (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X) (U : Set X)
    (lam : Fin k → ℝ) (i : Fin k) (W : ∀ x : X, Fin k → Submodule ℝ (TangentSpace I(d) x))
    (L : ℕ → Label X) (δ : ℕ → ℝ) : Prop :=
  let F := fun y => ⨆ l ∈ Finset.Iic i, W y l
  let h := flagEntropy μ T.toEquiv L (i.val+1)
  StronglySubordinate μ T.toEquiv lam i F (L (i.val+1)) ∧
    ∀ x ∈ U,
      let m := Module.finrank ℝ (F x)
      let b := ∑ j ∈ Finset.Iic i, lam j * Module.finrank ℝ (W x j)
      HasStrongVolume μ T.toEquiv (lam i) m ∧ h ≤ b ∧ (h = b ↔ δ (i.val+1) = m) ∧
      ∀ Q : Label X, StronglySubordinate μ T.toEquiv lam i F Q →
        (∀ᵐ y ∂μ, Exact (Q.law μ y) (δ (i.val+1))) ∧
        (Q.alg ≤ MeasurableSpace.comap T Q.alg → PartialEntropy.value Q.alg μ T = h) ∧
        (h = b ↔ ∀ᵐ y ∂μ, Q.law μ y ≪ (μH[(m : ℝ)] : Measure X)) ∧
        (h < b → ∀ᵐ y ∂μ, Q.law μ y ⟂ₘ (μH[(m : ℝ)] : Measure X))

/-- Geometric and measure-theoretic conclusions on the same flag. -/
structure VolumeFlag (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X)
    (U : Set X) (lam : Fin k → ℝ) (W : ∀ x : X, Fin k → Submodule ℝ (TangentSpace I(d) x))
    (q : ℕ) (L : ℕ → Label X) (δ : ℕ → ℝ) : Prop where
  spectrum : TangentSpectrum μ T U lam W
  flag : UnstableFlag μ T U lam W q L δ
  levels : ∀ i, 0 < lam i → VolumeLevel μ T U lam i W L δ
  regular : ∃ Y : Set X, MeasurableSet Y ∧ (∀ᵐ x ∂μ, x ∈ Y) ∧ Y ⊆ U ∧
    (∀ x, T x ∈ Y ↔ x ∈ Y) ∧ ∀ i, 0 < lam i →
      let F := fun y => ⨆ l ∈ Finset.Iic i, W y l
      ∀ x ∈ Y, LeafGeometry T.toEquiv lam i F x ∧
        SmoothAtom T.toEquiv Y (L (i.val+1)) (lam i) F x ∧
        ∀ v, InGap lam i v →
          DiskExhaustion T.toEquiv lam i F x (Module.finrank ℝ (F x)) v

namespace RegularSplitting

variable {a : Choice d X} {O : X → Set X} {B : ℝ} {E : Fin k → X → Submodule ℝ V(d)}
    {rank : Finset (Fin k) → ℕ} (R : RegularSplitting μ T (gen a T) U k lam E rank)
    (P : MetricPatches a O B) (ht : Ergodic T μ)
    (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    {α : ℝ} (hh : ChartHolder d T.symm α)
    (H : UnstableFlag μ T U lam (fun y j => tangentBand a y (E j y)) q L δ)

include R P ht hf hi hh H

theorem volume_level (i : Fin k) (hj : 0 < lam i) :
    VolumeLevel μ T U lam i (fun y j => tangentBand a y (E j y)) L δ := by
  obtain ⟨Z, _, hZ, _, _, hs⟩ := R.smooth_flag P ht hf hi hh H
  have hp := ht.toMeasurePreserving
  have ho := H.observations (i.val+1) (Nat.succ_pos _) ((H.positive i).mp hj)
  have hL := (H.intrinsic i hj).1.stronglySubordinate (hp.symm T) hi.continuous ho.inc
    (exists_inGap R.strict hj) hZ (fun x hx => hs x hx i hj)
  refine ⟨hL, fun x hx => ?_⟩
  dsimp only
  rw [R.tangent_rank x hx]
  obtain ⟨_, _, hb, he⟩ := H.prefix_bound hj hx
  rw [← R.rank_tangent_sum hx] at he
  refine ⟨R.strong_volume P ht hf hi hh i hj, hb, he, fun Q hQ => ?_⟩
  have hq := hQ.leafPartition (R.leaf_geometry P ht hf hi hh i)
  exact ⟨H.leaf_exact hj hq, H.leaf_partial hp hj hq,
    R.entropy_iff_ac P ht hf hi hh H hj hx hq,
    R.singular_of_entropy_lt_of_exact H hj hx (H.leaf_exact hj hq)⟩

theorem volume_flag :
    VolumeFlag μ T U lam (fun y j => tangentBand a y (E j y)) q L δ := by
  refine ⟨R.tangent_spectrum hf hi, H, R.volume_level P ht hf hi hh H, ?_⟩
  obtain ⟨Z, _, hZ, hu, _, hs⟩ := R.smooth_flag P ht hf hi hh H
  have hg := ae_all_iff.mpr (R.leaf_geometry P ht hf hi hh)
  have hd := ae_all_iff.mpr (R.global_disks P ht hf hi hh)
  obtain ⟨D, hD, hd', hgood⟩ := exists_measurable_conull_of_ae _ (hZ.and (hg.and hd))
  have hp := ht.toMeasurePreserving
  obtain ⟨Y, hm, hY, hsub, hI⟩ := invariant_core (T := T.toEquiv)
    hp (hp.symm T) hD (ae_iff.mpr hd')
  have hyz : Y ⊆ Z := fun _ hx => (hgood _ (hsub hx)).1
  refine ⟨Y, hm, hY, hyz.trans hu, hI, fun i hj x hx => ?_⟩
  have h := (hgood x (hsub hx)).2
  refine ⟨h.1 i, (hs x (hyz hx) i hj).mono hyz, fun v hv => ?_⟩
  rw [R.tangent_rank x (hu (hyz hx))]
  exact h.2 i v hv

end RegularSplitting
end LedrappierYoung
