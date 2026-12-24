import ErgodicTheory.Entropy.KolmogorovSinai.System
import Mathlib.Data.Fin.Rev

/-!
# Entropy under inversion

Pulling the backward name of length `n` to time `n-1` reverses its symbols.
This preserves the Shannon entropy already for each finite block.
-/

open MeasureTheory Set Filter ErgodicTheory.Entropy

namespace LedrappierYoung

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X}
    {ι : Type} [Fintype ι]

/-- The forward and backward joins have identical entropy at every length. -/
theorem ksEntropySeq_symm (h : MeasurePreserving T μ μ) (P : MeasurePartition μ ι)
    (n : ℕ) : ksEntropySeq T.symm P n = ksEntropySeq T P n := by
  let r : (Fin n → ι) ≃ (Fin n → ι) :=
    ⟨fun f i => f i.rev, fun f i => f i.rev, fun f => funext fun i => congrArg f (Fin.rev_rev i),
      fun f => funext fun i => congrArg f (Fin.rev_rev i)⟩
  rw [ksEntropySeq_def (h.symm T), ksEntropySeq_def h,
    ← entropy_pullback (h.iterate (n - 1)) (ksJoin (h.symm T) P n),
    ← entropy_reindex μ r (ksJoin h P n).cells]
  refine congrArg (entropy μ) (funext fun f => ?_)
  simp only [MeasurePartition.pullback_cells, ksJoin_cells, ksJoinCells_apply, preimage_iInter]
  refine iInter_congr_of_surjective Fin.rev Fin.rev_surjective fun i => ?_
  have hsub : n - 1 = i.val + i.rev.val := by rw [Fin.val_rev]; omega
  have hleft : Function.LeftInverse T.symm T := T.symm_apply_apply
  ext x
  symm
  change (⇑T.symm)^[i.val] ((⇑T)^[n - 1] x) ∈ P.cells (f i) ↔
    (⇑T)^[i.rev.val] x ∈ P.cells (f i.rev.rev)
  rw [hsub, Function.iterate_add_apply, hleft.iterate, Fin.rev_rev]

variable [IsProbabilityMeasure μ]

/-- Inversion preserves the entropy of every finite partition. -/
theorem ksEntropyPartition_symm (h : MeasurePreserving T μ μ) (P : MeasurePartition μ ι) :
    ksEntropyPartition T.symm P = ksEntropyPartition T P := by
  apply tendsto_nhds_unique (tendsto_ksEntropySeq (h.symm T) P)
  exact (tendsto_ksEntropySeq h P).congr fun n => by rw [ksEntropySeq_symm h]

/-- Invertible probability-preserving dynamics have the same Kolmogorov–Sinai
entropy in both directions of time. -/
theorem ksEntropy_symm (h : MeasurePreserving T μ μ) : ksEntropy μ T.symm = ksEntropy μ T := by
  unfold ksEntropy
  exact iSup_congr fun _ => iSup_congr fun P => congrArg (fun x : ℝ => (x : EReal))
    (ksEntropyPartition_symm h P)

end LedrappierYoung
