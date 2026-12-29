import LedrappierYoung.BandTube
import LedrappierYoung.TubeAC
import LedrappierYoung.LeafAC
import LedrappierYoung.DimensionRigidity
import LedrappierYoung.StrongFormula

/-!
# Entropy saturation at every positive Lyapunov exponent

If the partial entropy attains the sum of positive exponents with
multiplicity up to this level, the conditional measures on this strong
leaf are absolutely continuous. A strict deficit forces singularity.
No choice of a Jacobian away from the regular points enters this proof.
-/

open MeasureTheory ProbabilityTheory ErgodicTheory ErgodicTheory.Entropy Bundle Manifold Set Filter
open InvariantGraphs InvariantGraphs.LedrappierYoung SmoothDynamics.Frame
open scoped Matrix.Norms.L2Operator ENNReal

namespace LedrappierYoung.RegularSplitting

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," X ")" => (fun x : X => TangentSpace I(d) x)

variable {d k q : ℕ} {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [ChartedSpace V(d) X] [IsManifold I(d) 1 X] [RiemannianBundle TX(d,X)]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X}
    {a : Choice d X} {O : X → Set X} {B : ℝ} {U : Set X} {lam : Fin k → ℝ}
    {E : Fin k → X → Submodule ℝ V(d)} {rank : Finset (Fin k) → ℕ}
    {L : ℕ → Label X} {δ : ℕ → ℝ} {x : X} {i : Fin k} {Q : Label X}
    (R : RegularSplitting μ T (gen a T) U k lam E rank)
    (P : MetricPatches a O B) (ht : Ergodic T μ)
    (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    {α : ℝ} (hh : ChartHolder d T.symm α)
    (H : UnstableFlag μ T U lam (fun y j => tangentBand a y (E j y)) q L δ)

include R P ht hf hi hh H

theorem ac_of_entropy_eq (hj : 0 < lam i) (hx : x ∈ U)
    (he : flagEntropy μ T.toEquiv L (i.val+1) =
      ∑ j ∈ Finset.Iic i, lam j * Module.finrank ℝ (tangentBand a x (E j x))) :
    ∀ᵐ y ∂μ, (L (i.val+1)).law μ y ≪ (μH[(rank (Finset.Iic i) : ℝ)] : Measure X) := by
  obtain ⟨K, hK⟩ := generator_bound a hf hi
  have hK' (y : X) (_ : y ∈ U) : ‖gen a T y‖ ≤ max 1 K ∧ ‖(gen a T y)⁻¹‖ ≤ max 1 K :=
    ⟨(hK y).1.trans (le_max_right _ _), (hK y).2.trans (le_max_right _ _)⟩
  have ho := H.observations _ (Nat.succ_pos _) ((H.positive i).mp hj)
  refine ac_of_tube_lower ht hf.continuous hi.continuous (R.measurable_logJac (Finset.Iic i))
    (R.integrable_logJac _ (le_max_left _ _) hK') (R.rank_Iic_pos i) (H.intrinsic i hj).1
    ho.inc ho.step ?_ (exists_inGap R.strict hj)
    (R.band_tails P ht hf hi hh i) (R.band_tube_lower P ht hf hi hh i)
  rw [R.integral_logJac _ ht (le_max_left _ _) hK' x hx]
  simpa only [rank_tangentBand] using he

theorem entropy_iff_ac (hj : 0 < lam i) (hx : x ∈ U)
    (hQ : LeafPartition μ T.toEquiv (lam i) Q) :
    flagEntropy μ T.toEquiv L (i.val+1) =
      ∑ j ∈ Finset.Iic i, lam j * Module.finrank ℝ (tangentBand a x (E j x)) ↔
    ∀ᵐ y ∂μ, Q.law μ y ≪ (μH[(rank (Finset.Iic i) : ℝ)] : Measure X) := by
  refine ⟨fun he => ?_, R.entropy_eq_of_ac H hj hx (H.leaf_exact hj hQ)⟩
  exact ((H.intrinsic i hj).1.leafPartition.ac_iff hQ _).mp
    (R.ac_of_entropy_eq P ht hf hi hh H hj hx he)

end LedrappierYoung.RegularSplitting
