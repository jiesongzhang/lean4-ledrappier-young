import LedrappierYoung.DerivativeSpectrum
import LedrappierYoung.InverseEntropy
import LedrappierYoung.Subexponential
import LedrappierYoung.TypicalMass
import LedrappierYoung.SlowEntropy

/-!
# Entropy when the derivative spectrum has one weak sign

When there are no positive exponents, subexponential tracking and the mass
bound for small metric balls give zero entropy. With no negative exponents
we use the same argument for the inverse, realizing each of its exponents
on a vector with the opposite forward exponent.
-/

open MeasureTheory ErgodicTheory ErgodicTheory.Entropy Bundle Manifold Set Filter
open InvariantGraphs InvariantGraphs.LedrappierYoung
open SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open scoped Matrix.Norms.L2Operator Topology

namespace LedrappierYoung

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," X ")" => (fun x : X => TangentSpace I(d) x)

variable {d k : ℕ} {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [ChartedSpace V(d) X] [IsManifold I(d) 1 X] [RiemannianBundle TX(d,X)]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X}
    {a : Choice d X} {O : X → Set X} {B : ℝ} {U : Set X} {lam : Fin k → ℝ}
    {E : Fin k → X → Submodule ℝ V(d)} {rank : Finset (Fin k) → ℕ}

theorem RegularSplitting.nonpositive_entropy
    (R : RegularSplitting μ T (gen a T) U k lam E rank)
    (P : MetricPatches a O B) (ht : Ergodic T μ)
    (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    {α : ℝ} (hh : ChartHolder d T α) (hn : ∀ i, lam i ≤ 0) :
    ksEntropy μ T = 0 := by
  obtain ⟨D, p, g, L, M, u, hP, hF, hu, hball⟩ :=
    Atlas.manifold_atlas P (T := T.symm) hf hh
  obtain ⟨K, hK⟩ := generator_bound a hf hi
  have hD : AmbientDerivative univ g
      (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (gen a T x)) M α := by
    simp only [to_gen]
    exact hF
  have hs := R.subexponential_balls ht hK hP hD hu hball hn
  obtain ⟨m, emb, J, J', hπ, hj⟩ := hP.embedding hu hball
  exact ksEntropy_zero_of_slow ht hs (typical_mass μ hπ hj)

theorem RegularSplitting.one_sign_entropy
    (R : RegularSplitting μ T (gen a T) U k lam E rank)
    (P : MetricPatches a O B) (ht : Ergodic T μ)
    (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    {α : ℝ} (hh : ChartHolder d T α) (hhi : ChartHolder d T.symm α)
    (h : (∀ i, lam i ≤ 0) ∨ ∀ i, 0 ≤ lam i) : ksEntropy μ T = 0 := by
  rcases h with hn | hp
  · exact R.nonpositive_entropy P ht hf hi hh hn
  have ht' : Ergodic T.symm μ := Ergodic.symm (e := T) ht
  obtain ⟨k', lam', E', rank', U', R'⟩ := derivative_splitting a (T := T.symm) ht' hi hf
  rw [← ksEntropy_symm (T := T) ht.toMeasurePreserving]
  refine R'.nonpositive_entropy P ht' hi hf hhi ?_
  obtain ⟨x, hx, hx'⟩ := (R.full.and R'.full).exists
  intro i
  obtain ⟨v, hv, _, hn⟩ := (R'.tangent_rates hi hf x hx').realized i
  obtain ⟨j, hj⟩ := (R.tangent_rates hf hi x hx).forward v hv
  have he : -lam' i = lam j := tendsto_nhds_unique hn.2 hj.2
  exact neg_nonneg.mp (he.symm ▸ hp j)

end LedrappierYoung
