import LedrappierYoung.DerivativeSpectrum
import LedrappierYoung.IntrinsicDimension

/-!
# The entropy and dimension formula in tangent spaces

The statement uses only the Riemannian derivative, metric balls, measurable
partitions and their conditional laws. The spectrum is indexed in strictly
decreasing order. Level zero has entropy and dimension zero. The case of
no positive exponent is allowed, with an empty flag.
-/

noncomputable section

open MeasureTheory ErgodicTheory ErgodicTheory.Entropy Bundle Manifold Set Filter
open InvariantGraphs InvariantGraphs.LedrappierYoung
open SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open scoped Matrix.Norms.L2Operator Topology

namespace LedrappierYoung

open Recurrent

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," X ")" => (fun x : X => TangentSpace I(d) x)

variable {d k : ℕ} {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [ChartedSpace V(d) X] [IsManifold I(d) 1 X] [RiemannianBundle TX(d,X)]

/-- A two-sided tangent splitting, with constant multiplicities on an
invariant conull set. The rate characterization uses iterates of the map
on the manifold in both directions. -/
structure TangentSpectrum (μ : Measure X) (T : X ≃ᵐ X) (U : Set X)
    (lam : Fin k → ℝ) (W : ∀ x : X, Fin k → Submodule ℝ (TangentSpace I(d) x)) : Prop where
  regular : MeasurableSet U
  full : ∀ᵐ x ∂μ, x ∈ U
  invariant : ∀ x, T x ∈ U ↔ x ∈ U
  decreasing : StrictAnti lam
  rates : ∀ x ∈ U, TangentRates d T x lam (W x)
  equivariant : ∀ x ∈ U, ∀ i,
    (W x i).map (mfderiv I(d) I(d) T x).toLinearMap = W (T x) i
  ranks : ∀ x ∈ U, ∀ y ∈ U, ∀ S : Finset (Fin k),
    Module.finrank ℝ (⨆ i ∈ S, W x i : Submodule ℝ (TangentSpace I(d) x)) =
      Module.finrank ℝ (⨆ i ∈ S, W y i : Submodule ℝ (TangentSpace I(d) y))

/-- The flag and all its conditional dimensions are realized simultaneously.
The disk has the dimension of the sum of the corresponding fast tangent
spaces. The formula also applies to other partitions passing the local
test, in the sense of equality of their exact dimensions. -/
structure UnstableFlag (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X)
    (U : Set X) (lam : Fin k → ℝ) (W : ∀ x : X, Fin k → Submodule ℝ (TangentSpace I(d) x))
    (q : ℕ) (L : ℕ → Label X) (δ : ℕ → ℝ) : Prop where
  positive : ∀ j, 0 < lam j ↔ j.val < q
  length : q ≤ k
  zero : δ 0 = 0
  nested : ∀ i, i < q → (L (i+1)).alg ≤ (L i).alg
  observations : ∀ i, 1 ≤ i → i ≤ q → ObservationData μ T (L i) (flagEntropy μ T.toEquiv L i)
  endpoint : (flagEntropy μ T.toEquiv L q : EReal) = ksEntropy μ T
  disks : ∃ Y : Set X, MeasurableSet Y ∧ (∀ᵐ x ∂μ, x ∈ Y) ∧ Y ⊆ U ∧
    (∀ x, T x ∈ Y ↔ x ∈ Y) ∧ ∀ j, 0 < lam j → ∃ b, 0 < b ∧ b < lam j ∧
      ∀ v, b < v → v < lam j → ∀ᵐ x ∂μ, AtomDisk T.toEquiv Y (L (j.val+1)) v
        (EuclideanSpace ℝ (Fin (Module.finrank ℝ
          (⨆ i ∈ Finset.Iic j, W x i : Submodule ℝ (TangentSpace I(d) x))))) x

  exact : ∀ᵐ x ∂μ, ∀ i, 1 ≤ i → i ≤ q → Exact ((L i).law μ x) (δ i)
  intrinsic : ∀ j, 0 < lam j → FastPartition μ T.toEquiv (lam j) (L (j.val+1)) ∧
    ∀ Q : Label X, FastPartition μ T.toEquiv (lam j) Q →
      ∀ᵐ x ∂μ, Exact (Q.law μ x) (δ (j.val+1))
  step : ∀ j, 0 < lam j →
    0 ≤ δ (j.val+1) - δ j.val ∧
    (∀ x ∈ U, δ (j.val+1) - δ j.val ≤ Module.finrank ℝ (W x j)) ∧
    flagEntropy μ T.toEquiv L (j.val+1) - flagEntropy μ T.toEquiv L j.val =
      lam j * (δ (j.val+1) - δ j.val)
  total : ksEntropy μ T =
    ((∑ j : Fin k with 0 < lam j, lam j * (δ (j.val+1) - δ j.val) : ℝ) : EReal)
  ruelle : ∀ x ∈ U,
    let S := Finset.univ.filter (fun j => 0 < lam j)
    let bound := ∑ j ∈ S, lam j * Module.finrank ℝ (W x j)
    ksEntropy μ T ≤ (bound : EReal) ∧
    (ksEntropy μ T = (bound : EReal) ↔ δ q =
      Module.finrank ℝ (⨆ j ∈ S, W x j : Submodule ℝ (TangentSpace I(d) x)))

/-- No frame or choice of background partition occurs in the statement. -/
def RiemannianFormula (d : ℕ) {X : Type} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [CompactSpace X] [ChartedSpace V(d) X] [IsManifold I(d) 1 X]
    [RiemannianBundle TX(d,X)] (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X) : Prop :=
  ∃ (k : ℕ) (lam : Fin k → ℝ) (U : Set X)
    (W : ∀ x : X, Fin k → Submodule ℝ (TangentSpace I(d) x))
    (q : ℕ) (L : ℕ → Label X) (δ : ℕ → ℝ),
    TangentSpectrum μ T U lam W ∧ (∀ i, lam i ≠ 0) ∧ UnstableFlag μ T U lam W q L δ

/-- Almost surely there is no nonzero tangent vector of forward rate zero.
Existence of all rates follows from the multiplicative ergodic theorem. -/
def NoZeroRate (d : ℕ) {X : Type} [MetricSpace X] [MeasurableSpace X]
    [ChartedSpace V(d) X] [RiemannianBundle TX(d,X)] (μ : Measure X) (T : X → X) : Prop :=
  ∀ᵐ x ∂μ, ∀ v : TangentSpace I(d) x, v ≠ 0 → ¬ HasRate (tangentNorm d T x v) 0

end LedrappierYoung
