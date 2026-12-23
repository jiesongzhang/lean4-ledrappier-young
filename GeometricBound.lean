import Terminal
import RateBridge

/-!
# Finite flags and their partial entropies

The last partition records the past of a finite observation. Intermediate
levels may have arbitrary standard Borel labels. The comparison of relative
masses at adjacent levels remains an explicit hypothesis.
-/

open MeasureTheory MeasurableSpace Set Filter Metric ErgodicTheory.Entropy
open SmoothDynamics.Subordinate InvariantGraphs.RateBridge
open scoped Topology ENNReal

namespace InvariantGraphs.GeometricBound

noncomputable section

section Single
variable {X : Type} [MetricSpace X] [mX : MeasurableSpace X] [StandardBorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ X} {L : ℕ → Label X}
  {q : ℕ} {χ : ℕ → ℝ}

/-- A concrete sufficient criterion for an entropy-realising last level. -/
def FinitePast (T : X ≃ X) (A : MeasurableSpace X) : Prop :=
  ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y) (_ : Fintype Y)
    (a : X → Y), Measurable[mX] a ∧ A = pastAlg T a

/-- Relative compares conditional masses at two successive levels.
In particular, the measure at each level is fixed by its label. -/
structure Geometry (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ X)
    (L : ℕ → Label X) (q : ℕ) (χ : ℕ → ℝ) : Prop where
  increasing : ∀ i, 1 ≤ i → i ≤ q → (L i).alg ≤ (L i).alg.comap T
  separates : ∀ i, 1 ≤ i → i ≤ q → ∃ S : Set X, MeasurableSet S ∧
    (∀ᵐ x ∂μ, x ∈ S) ∧ InjOn (fun x (n : ℕ) => (L i).l (T^[n] x)) S
  terminal : FinitePast T (L q).alg
  compare : ∀ i, i < q → ∀ᵐ x ∂μ,
    Relative (χ (i+1)) (balls μ L i x) (balls μ L (i+1) x)
      (cylinder μ T L i x) (cylinder μ T L (i+1) x)

/-- The partial entropies used in the estimate are defined by the labels. -/
def entropy (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ X)
    (L : ℕ → Label X) (i : ℕ) := PartialEntropy.value (L i).alg μ T

omit [MetricSpace X] in
theorem inverse_measurable (hf : Measurable T) : Measurable T.symm := by
  have he := hf.measurableEmbedding T.injective
  apply he.measurable_comp_iff.mp
  rw [show T ∘ T.symm = id from funext T.apply_symm_apply]
  exact measurable_id

namespace Geometry
variable (G : Geometry μ T L q χ) (hT : Ergodic T μ) (hq : 1 ≤ q)

include G hT

theorem generates (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ q) :
    mX ≤ eventuallyMeasurableSpace (⨆ n : ℕ, (L i).alg.comap (T^[n])) (ae μ) := by
  obtain ⟨S, hs, hfull, hinj⟩ := G.separates i hi hi'
  exact generating_of_injOn hT.toMeasurePreserving.measurable (L i).meas hs hfull hinj

include hq

theorem last : (entropy μ T L q : EReal) = ksEntropy μ T := by
  obtain ⟨Y, m, std, fin, a, ha, he⟩ := G.terminal
  have hg := G.generates hT q hq le_rfl
  rw [he] at hg
  have hi := inverse_measurable hT.toMeasurePreserving.measurable
  have ht := Terminal.pastEntropy_eq_ksEntropy hT.toMeasurePreserving hi ha hg
  have hf : ksEntropy μ T ≠ ⊤ := ht.symm.trans_ne (EReal.coe_ne_top _)
  have hv := PartialEntropy.oneStep_value (L q).le (G.increasing q hq le_rfl)
    hT.toMeasurePreserving hf
  unfold entropy
  rw [he] at hv ⊢
  rw [IsLUB.unique hv (PartitionBridge.past_step hT.toMeasurePreserving.measurable hi ha)]
  exact ht

theorem observations (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ q) :
    ObservationData μ T (L i) (entropy μ T L i) :=
  PartialEntropy.observationData (L i) hT.toMeasurePreserving
    ((G.last hT hq).symm.trans_ne (EReal.coe_ne_top _)) (G.increasing i hi hi')
    (G.generates hT i hi hi')

theorem rates : Rates μ T L q χ (entropy μ T L) where
  mass i hi hi' := cylinder_rate hT hi (G.observations hT hq i hi hi')
  compare := G.compare

end Geometry
end Single
end
end InvariantGraphs.GeometricBound
