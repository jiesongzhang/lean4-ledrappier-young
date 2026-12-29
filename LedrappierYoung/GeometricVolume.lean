import LedrappierYoung.GlobalLeaf
import LedrappierYoung.RestrictLeafKernel
import LedrappierYoung.LeafJacobianChange

/-!
# Geometric leaf and atom volumes

The dimension is the full rank of the band. Both kernels are constructed
from ambient Hausdorff measure. The atom kernel uses only the label as
its measurable input.
-/

noncomputable section

open MeasureTheory ProbabilityTheory ErgodicTheory Bundle Manifold Set Filter
open InvariantGraphs SmoothDynamics.Frame SmoothDynamics.FastLeaves
open scoped ENNReal Matrix.Norms.L2Operator

namespace LedrappierYoung

variable {X : Type} [MetricSpace X] [mX : MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X} {χ : ℝ} {m : ℕ} {L : Label X}

def HasStrongVolume (μ : Measure X) (T : X ≃ X) (χ : ℝ) (m : ℕ) : Prop :=
  ∃ K : Kernel X X, IsSFiniteKernel K ∧ ∀ᵐ x ∂μ,
    K x = (μH[(m : ℝ)] : Measure X).restrict (strongLeaf T χ x) ∧
    SigmaFinite (K x) ∧ 0 < K x univ ∧ dimH (strongLeaf T χ x) = m

def atomVolume (T : X ≃ X) (χ : ℝ) (m : ℕ) (L : Label X) (x : X) : Measure X :=
  (μH[(m : ℝ)] : Measure X).restrict (strongLeaf T χ x ∩ {y | L.l y = L.l x})

omit mX [BorelSpace X] [CompactSpace X] in
theorem strongLeaf_eq {S : X ≃ X} {x y : X} (h : y ∈ strongLeaf S χ x) :
    strongLeaf S χ y = strongLeaf S χ x := by
  ext z
  constructor
  · intro hz a ha ha'
    rw [← leaf_eq (h a ha ha')]
    exact hz a ha ha'
  · intro hz a ha ha'
    rw [leaf_eq (h a ha ha')]
    exact hz a ha ha'

theorem HasStrongVolume.atom (H : HasStrongVolume μ T.toEquiv χ m)
    (hleaf : ∀ᵐ x ∂μ, ∀ᵐ y ∂L.law μ x, y ∈ strongLeaf T.toEquiv χ x) :
    ∃ V : @Kernel X X L.alg mX, IsSFiniteKernel V ∧
      ∀ᵐ x ∂μ, V x = atomVolume T.toEquiv χ m L x := by
  obtain ⟨K, hK, hk⟩ := H
  exact restrict_leaf_kernel (L := L) (H := (μH[(m : ℝ)] : Measure X))
    (D := strongLeaf T.toEquiv χ) ⟨K, hK, hk.mono fun _ h => h.1⟩
    (hleaf.mono fun _ hx => hx.mono fun _ hy => strongLeaf_eq hy)

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," X ")" => (fun x : X => TangentSpace I(d) x)

variable {d k : ℕ} [ChartedSpace V(d) X] [IsManifold I(d) 1 X] [RiemannianBundle TX(d,X)]
    {a : Choice d X} {O : X → Set X} {B : ℝ} {U : Set X} {lam : Fin k → ℝ}
    {E : Fin k → X → Submodule ℝ V(d)} {rank : Finset (Fin k) → ℕ}

theorem exists_inGap {i : Fin k} (hs : StrictAnti lam) (hj : 0 < lam i) :
    ∃ b, InGap lam i b := by
  obtain ⟨_, _, τ, _, hband, hlow, hhigh⟩ :=
    slower_interval (i := i) (lam := lam) (τ := lam i) fun _ h => hs h
  obtain ⟨b, hb, hb'⟩ := exists_between (max_lt hj hhigh)
  obtain ⟨h₀, hτ⟩ := max_lt_iff.mp hb
  refine ⟨b, h₀, hb', fun l hl => ?_⟩
  linarith only [hlow, hτ, (hband l (Finset.mem_Ioi.mpr hl)).2]

theorem RegularSplitting.rank_Iic_pos {Z : Type} [MeasurableSpace Z]
    {ν : Measure Z} [IsProbabilityMeasure ν] {S : Z ≃ᵐ Z} {A : Z → Matrix (Fin d) (Fin d) ℝ}
    {Y : Set Z} {E₀ : Fin k → Z → Submodule ℝ V(d)}
    (R : RegularSplitting ν S A Y k lam E₀ rank) (i : Fin k) : 0 < rank (Finset.Iic i) := by
  obtain ⟨x, hx⟩ := R.full.exists
  rw [← (R.band (Finset.Iic i)).rank x hx]
  apply Nat.pos_of_ne_zero
  intro h
  have hle : E₀ i x ≤ ⨆ l ∈ Finset.Iic i, E₀ l x :=
    le_iSup₂_of_le i (Finset.mem_Iic.mpr le_rfl) le_rfl
  rw [Submodule.finrank_eq_zero.mp h] at hle
  exact R.nonzero x hx i (bot_unique hle)

theorem RegularSplitting.strong_volume (R : RegularSplitting μ T (gen a T) U k lam E rank)
    (P : MetricPatches a O B) (ht : Ergodic T μ) (hf : ContMDiff I(d) I(d) 1 T)
    (hi : ContMDiff I(d) I(d) 1 T.symm) {α : ℝ} (hh : ChartHolder d T.symm α)
    (i : Fin k) (hj : 0 < lam i) :
    HasStrongVolume μ T.toEquiv (lam i) (rank (Finset.Iic i)) := by
  obtain ⟨b, hb⟩ := exists_inGap R.strict hj
  obtain ⟨_, _, hL, _⟩ := R.lipschitz_both P hf hi hh
  have hm := R.rank_Iic_pos i
  exact exists_strong_volume (T := T.toEquiv) (ht.toMeasurePreserving.symm T)
    hi.continuous hL hb hm ((R.leaf_geometry P ht hf hi hh i).and
      (R.full.mono fun x hx => R.tangent_rank x hx (Finset.Iic i)))

end LedrappierYoung
