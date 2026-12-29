import LedrappierYoung.CountableDimension
import LedrappierYoung.LeafPartition
import LedrappierYoung.ContractingGenerator
import LedrappierYoung.RiemannianFormula

/-!
# Independence of the partition at each positive Lyapunov rate

Local containment and a weighted leaf neighbourhood suffice for the
dimension comparison. If the replacement label is increasing and
pairs in its fibres are backward asymptotic, the one-step entropy of
that label itself equals the corresponding partial entropy.
-/

open MeasureTheory Set Filter ErgodicTheory.Entropy Bundle Manifold
open InvariantGraphs InvariantGraphs.LedrappierYoung SmoothDynamics.FastLeaves

namespace LedrappierYoung

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [CompactSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ X} {χ a b : ℝ} {L M : Label X}

theorem LeafPartition.exact (hL : LeafPartition μ T χ L) (hM : LeafPartition μ T χ M)
    (hd : ∀ᵐ x ∂μ, Exact (L.law μ x) a) :
    ∀ᵐ x ∂μ, Exact (M.law μ x) a := by
  obtain ⟨Y, hY, hc⟩ := hL.countable hM
  obtain ⟨Z, hZ, hc'⟩ := hM.countable hL
  exact countable_dimension_transfer (L := L) (M := M) hY hZ hc hc' hd

theorem LeafPartition.positive (hL : LeafPartition μ T χ L) (hM : LeafPartition μ T χ M) :
    ∀ᵐ x ∂μ, 0 < (L.law μ x).real {y | M.l y = M.l x} := by
  obtain ⟨Y, hY, hc⟩ := hL.countable hM
  exact positive_of_countable_fibres (L := L) (M := M) hY hc

theorem LeafPartition.entropy_eq (hL : LeafPartition μ T χ L) (hM : LeafPartition μ T χ M)
    (ht : MeasurePreserving T μ μ) (ho : ObservationData μ T L a) (hp : ObservationData μ T M b) :
    a = b :=
  le_antisymm
    (ConcreteEntropy.compare_of_positive L.le M.l M.meas ht ho.inc hp.inc hp.gen
      ho.step hp.step (hL.positive hM))
    (ConcreteEntropy.compare_of_positive M.le L.l L.meas ht hp.inc ho.inc ho.gen
      hp.step ho.step (hM.positive hL))

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," X ")" => (fun x : X => TangentSpace I(d) x)

variable {d k q : ℕ} [ChartedSpace V(d) X] [IsManifold I(d) 1 X]
    [RiemannianBundle TX(d,X)] {f : X ≃ᵐ X} {U : Set X} {lam : Fin k → ℝ}
    {W : ∀ x : X, Fin k → Submodule ℝ (TangentSpace I(d) x)}
    {P : ℕ → Label X} {δ : ℕ → ℝ} {j : Fin k}

/-- The exact conditional dimension applies even to a label with no
dynamical compatibility or uniform contraction bound on its atoms. -/
theorem UnstableFlag.leaf_exact (H : UnstableFlag μ f U lam W q P δ)
    (hj : 0 < lam j) (hM : LeafPartition μ f.toEquiv (lam j) M) :
    ∀ᵐ x ∂μ, Exact (M.law μ x) (δ (j.val+1)) :=
  (H.intrinsic j hj).1.leafPartition.exact hM
    (H.exact.mono fun _ hx => hx _ (Nat.succ_pos _) ((H.positive j).mp hj))

/-- No generation or finite-symbol hypothesis is required of the
increasing partition. Global asymptoticity supplies generation. -/
theorem UnstableFlag.leaf_entropy (H : UnstableFlag μ f U lam W q P δ)
    (ht : MeasurePreserving f μ μ) (hj : 0 < lam j)
    (hM : LeafPartition μ f.toEquiv (lam j) M)
    (hinc : M.alg ≤ MeasurableSpace.comap f M.alg)
    {Y : Set X} (hY : ∀ᵐ x ∂μ, x ∈ Y)
    (h : ∀ᵐ x ∂μ, ∀ y ∈ Y, M.l x = M.l y →
      ∃ b : ℝ, 0 < b ∧ y ∈ leaf f.toEquiv b x) :
    PartialEntropy.value M.alg μ f = flagEntropy μ f.toEquiv P (j.val+1) := by
  have hgen := generating_of_fast_fibres (L := M) (T := f.toEquiv) ht f.symm.measurable hY h
  have hfin : ksEntropy μ f ≠ ⊤ := by rw [← H.endpoint]; exact EReal.coe_ne_top _
  exact hM.entropy_eq (H.intrinsic j hj).1.leafPartition ht
    (PartialEntropy.observationData M ht hfin hinc hgen)
    (H.observations _ (Nat.succ_pos _) ((H.positive j).mp hj))

end LedrappierYoung
