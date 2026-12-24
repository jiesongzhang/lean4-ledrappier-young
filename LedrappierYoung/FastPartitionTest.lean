import LedrappierYoung.LocalAgreement
import LedrappierYoung.DiskFormula

/-!
# Comparing arbitrary local fast partitions

The cutoff used to include a neighbourhood may depend on the partition.
A common rate above both cutoffs suffices for comparing their atoms.
-/

open Filter MeasureTheory Set InvariantGraphs
open InvariantGraphs.LedrappierYoung ErgodicTheory.Entropy

namespace LedrappierYoung

open Recurrent

variable {X : Type} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ X} {χ : ℝ} {L M : Label X}

/-- A test for a measurable partition at a given positive rate.
The contraction estimate is local and its constants are pointwise.
Neither equivariance nor a finite-symbol description is required. -/
def FastPartition (μ : Measure X) (T : X ≃ X) (χ : ℝ) (L : Label X) : Prop :=
  ∃ (W : Set X) (b : ℝ), (∀ᵐ x ∂μ, x ∈ W) ∧ 0 < b ∧ b < χ ∧
    SubordinateAt μ T W L b ∧ ∀ a : ℝ, b < a → a < χ → ContractsOnAtom μ T W L a

theorem FastPartition.agree (hL : FastPartition μ T χ L) (hM : FastPartition μ T χ M)
    (hi : Continuous T.symm) :
    ∃ W : Set X, (∀ᵐ x ∂μ, x ∈ W) ∧ ∀ᵐ x ∂μ, ∃ r : ℝ, 0 < r ∧
      ∀ y ∈ W, dist x y < r → (L.l x = L.l y ↔ M.l x = M.l y) := by
  obtain ⟨U, b, hu, _, hb, hs, hc⟩ := hL
  obtain ⟨V, c, hv, _, hc', hs', hd⟩ := hM
  obtain ⟨a, h, ha⟩ := exists_between (max_lt hb hc')
  obtain ⟨h₁, h₂⟩ := max_lt_iff.mp h
  exact ⟨U ∩ V, hu.and hv, local_agreement hi h₁ h₂ hs hs' (hc _ h₁ ha) (hd _ h₂ ha)⟩

variable [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure μ]
    {I : Type} [MeasurableSpace I] {w : X → I} {d k : ℕ} {U : Set X}
    {lam : Fin k → ℝ} {rank : Finset (Fin k) → ℕ}
    {E : Fin k → X → Submodule ℝ (EuclideanSpace ℝ (Fin d))}

/-- The constructed partitions meet the comparison test. Every entropy
increment uses the dimensions of exactly these partitions. -/
theorem DiskFormula.fast_partitions (h : DiskFormula μ T U lam E rank w) :
    ∃ (L : ℕ → Label X) (δ : ℕ → ℝ), δ 0 = 0 ∧
      (∀ j, 0 < lam j → FastPartition μ T (lam j) (L (j.val+1)) ∧
        (∀ᵐ x ∂μ, Exact ((L (j.val+1)).law μ x) (δ (j.val+1))) ∧
        0 ≤ δ (j.val+1) - δ j.val ∧ (∀ x ∈ U, δ (j.val+1) - δ j.val ≤ Module.finrank ℝ (E j x)) ∧
        flagEntropy μ T L (j.val+1) - flagEntropy μ T L j.val =
          lam j * (δ (j.val+1) - δ j.val)) ∧
      ksEntropy μ T = ((∑ j : Fin k with 0 < lam j,
        lam j * (δ (j.val+1) - δ j.val) : ℝ) : EReal) := by
  obtain ⟨q, τ, β, W, L, δ, hq, _, hβ, hcut, _, _, hW, hU, _, _, _, _, _, hgeo,
    hzero, he, hsum, hbound⟩ := h
  refine ⟨L, δ, hzero, ?_, hsum⟩
  intro j hj
  obtain ⟨b, hb, hb'⟩ := exists_between (hcut _ hj).1
  obtain ⟨x, hx⟩ := hW.exists
  obtain ⟨hn, _, hs⟩ := (hbound x (hU hx)).2.1 j hj
  refine ⟨⟨W, b, hW, hβ.trans (max_lt_iff.mp hb).1, hb', (hgeo j hj _ hb hb').1,
    fun a ha ha' => contractsOnAtom_of_disk (hgeo j hj a (hb.trans ha) ha').2⟩,
    he.mono (fun _ hx => hx _ (Nat.succ_pos _) ((hq j).mp hj)), hn, ?_, hs⟩
  exact fun y hy => ((hbound y hy).2.1 j hj).2.1

end LedrappierYoung
