import LedrappierYoung.LeafVolume
import LedrappierYoung.BandJacobian
import LedrappierYoung.RiemannianFormula

/-!
# Equality at a positive level relative to a volume family

The potential in the change-of-variables hypothesis is the determinant
of the cocycle on the corresponding sum of exponent spaces. Its integral
is computed by the two-sided growth estimates.
-/

noncomputable section

open MeasureTheory ProbabilityTheory ErgodicTheory ErgodicTheory.Entropy Bundle Manifold Set Filter
open InvariantGraphs InvariantGraphs.LedrappierYoung SmoothDynamics.Frame
open scoped Matrix.Norms.L2Operator

namespace LedrappierYoung.RegularSplitting

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," X ")" => (fun x : X => TangentSpace I(d) x)

variable {d k : ℕ} {X : Type} [MetricSpace X] [mX : MeasurableSpace X]
    [BorelSpace X] [CompactSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X ≃ᵐ X} {U : Set X} {lam : Fin k → ℝ} {E : Fin k → X → Submodule ℝ V(d)}
    {rank : Finset (Fin k) → ℕ} {A : X → Matrix (Fin d) (Fin d) ℝ}

theorem entropy_ac (R : RegularSplitting μ T A U k lam E rank)
    (I : Finset (Fin k)) (ht : Ergodic T μ) {K : ℝ} (hk : 1 ≤ K)
    (hK : ∀ x ∈ U, ‖A x‖ ≤ K ∧ ‖(A x)⁻¹‖ ≤ K)
    {L : Label X} {χ h : ℝ} (hl : FastPartition μ T.toEquiv χ L)
    (ho : ObservationData μ T L h)
    {V : @Kernel X X L.alg mX} [IsSFiniteKernel V]
    (H : JacobianFamily μ T L V (R.logJac I)) (x : X) (hx : x ∈ U) :
    let b := ∑ i ∈ I, lam i * Module.finrank ℝ (E i x)
    h ≤ b ∧ (h = b ↔ ∀ᵐ y ∂μ, L.law μ y ≪ V y) ∧
    (h = b ↔ ∀ᵐ y ∂μ, L.law μ y =
      (weightedFamily T L V (R.logJac I) y univ)⁻¹ • weightedFamily T L V (R.logJac I) y) := by
  have h := H.entropy_ac ht hl ho.inc ho.step (R.integrable_logJac I hk hK)
  rw [R.integral_logJac I ht hk hK x hx] at h
  exact h

variable [ChartedSpace V(d) X] [IsManifold I(d) 1 X] [RiemannianBundle TX(d,X)]
    {a : Choice d X} {q : ℕ} {L : ℕ → Label X} {δ : ℕ → ℝ}

/-- The reference hypothesis concerns only the unweighted measure,
its change of variables and the backward distortion series. -/
theorem flag_density (R : RegularSplitting μ T (gen a T) U k lam E rank)
    (ht : Ergodic T μ) (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    (H : UnstableFlag μ T U lam (fun x j => tangentBand a x (E j x)) q L δ)
    (i : Fin k) (hi' : 0 < lam i)
    {V : @Kernel X X (L (i.val+1)).alg mX} [IsSFiniteKernel V]
    (hV : JacobianFamily μ T (L (i.val+1)) V (R.logJac (Finset.Iic i))) (x : X) (hx : x ∈ U) :
    flagEntropy μ T.toEquiv L (i.val+1) =
      ∑ j ∈ Finset.Iic i, lam j * Module.finrank ℝ (tangentBand a x (E j x)) ↔
      ∀ᵐ y ∂μ, (L (i.val+1)).law μ y ≪ V y := by
  obtain ⟨K, hK⟩ := generator_bound a hf hi
  have hK' (y : X) (_ : y ∈ U) : ‖gen a T y‖ ≤ max 1 K ∧ ‖(gen a T y)⁻¹‖ ≤ max 1 K :=
    ⟨(hK y).1.trans (le_max_right _ _), (hK y).2.trans (le_max_right _ _)⟩
  have ho := H.observations _ (Nat.succ_pos _) ((H.positive i).mp hi')
  simp only [rank_tangentBand]
  exact (R.entropy_ac _ ht (le_max_left _ _) hK' (H.intrinsic i hi').1 ho hV x hx).2.1

end LedrappierYoung.RegularSplitting
