import LedrappierYoung.RiemannianFormula

/-!
# A single distinct positive exponent

The multiplicity of the positive exponent is unrestricted. The formula
determines the conditional dimension of any fast partition from the
entropy and the forward growth rates of actual tangent vectors.
-/

noncomputable section

open MeasureTheory ErgodicTheory ErgodicTheory.Entropy Bundle Manifold Set Filter
open InvariantGraphs InvariantGraphs.LedrappierYoung
open SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open scoped Matrix.Norms.L2Operator Topology

namespace LedrappierYoung

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," X ")" => (fun x : X => TangentSpace I(d) x)

variable {d : ℕ} {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [ChartedSpace V(d) X] [IsManifold I(d) 1 X] [RiemannianBundle TX(d,X)]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X}

/-- If the set of positive forward rates is a singleton, its unique
element times the conditional dimension is the KS entropy. -/
theorem RiemannianFormula.one_positive (H : RiemannianFormula d μ T) {χ : ℝ} (hc : 0 < χ)
    (hs : ∀ᵐ x ∂μ, ∀ r : ℝ, 0 < r →
      ((∃ v : TangentSpace I(d) x, v ≠ 0 ∧ HasRate (tangentNorm d T x v) r) ↔ r = χ)) :
    ∃ δ : ℝ, 0 ≤ δ ∧ ksEntropy μ T = ((χ * δ : ℝ) : EReal) ∧
      (∃ L : Label X, FastPartition μ T.toEquiv χ L) ∧
      ∀ L : Label X, FastPartition μ T.toEquiv χ L → ∀ᵐ x ∂μ, Exact (L.law μ x) δ := by
  obtain ⟨n, lam, U, W, q, L, δ, S, _, F⟩ := H
  obtain ⟨x, hx, h⟩ := (S.full.and hs).exists
  obtain ⟨v, hv, hr⟩ := (h χ hc).mpr rfl
  obtain ⟨i, hi⟩ := (S.rates x hx).forward v hv
  have he := tendsto_nhds_unique hi.2 hr.2
  have hp : 0 < lam i := he.symm ▸ hc
  have hu (j : Fin n) (hj : 0 < lam j) : j = i := by
    obtain ⟨w, hw, h', _⟩ := (S.rates x hx).realized j
    exact S.decreasing.injective (((h _ hj).mp ⟨w, hw, h'⟩).trans he.symm)
  have hz : i.val = 0 := by
    let j : Fin n := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
    have hj : 0 < lam j := hp.trans_le (S.decreasing.antitone (Nat.zero_le i.val))
    rw [← hu j hj]
  have hset : Finset.univ.filter (fun j => 0 < lam j) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨hu j, fun e => e.symm ▸ hp⟩
  have hflag := F.intrinsic i hp
  rw [he] at hflag
  refine ⟨δ (i.val+1), ?_, ?_, ⟨_, hflag.1⟩, hflag.2⟩
  · have hle := sub_nonneg.mp (F.step i hp).1
    rwa [show δ i.val = 0 by rw [hz, F.zero]] at hle
  · rw [F.total, hset, Finset.sum_singleton, he, show δ i.val = 0 by rw [hz, F.zero], sub_zero]

end LedrappierYoung
