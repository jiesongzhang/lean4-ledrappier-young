import ErgodicTheory.Entropy.Product.Identity
import ErgodicTheory.Entropy.GeneratorTheoremTwoSided

/-!
# Computing system entropy from a fixed sequence of finite partitions

Any increasing sequence of finite partitions generating the ambient
σ-algebra computes KS entropy. The standard Borel choice `cgFin` works
simultaneously for every probability measure and every preserving map.
The extended nonnegative real formulation allows infinite entropy.
-/

open MeasureTheory Filter ErgodicTheory.Entropy
open scoped Topology

namespace LedrappierYoung

variable {X : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X}

/-- Refining a partition increases its entropy rate. -/
theorem ksEntropyPartition_mono_of_generatedSigmaAlgebra_le
    {ι κ : Type*} [Fintype ι] [Fintype κ] (ht : MeasurePreserving T μ μ)
    {P : MeasurePartition μ ι} {Q : MeasurePartition μ κ}
    (hle : generatedSigmaAlgebra μ P ≤ generatedSigmaAlgebra μ Q) :
    ksEntropyPartition T P ≤ ksEntropyPartition T Q := by
  have hzero := condEntropy_eq_zero_of_measurable (generatedSigmaAlgebra_le Q) P
    (fun i => hle _ (measurableSet_generatedSigmaAlgebra_cell P i))
  simpa only [hzero, add_zero] using ksEntropyPartition_le_add_condEntropy ht P Q

/-- The entropy of each test partition is approximated from below
by its rate minus the conditional cost of the unresolved information. -/
theorem ksEntropy_toENNReal_eq_iSup_of_generating (ht : MeasurePreserving T μ μ)
    (P : ℕ → Σ k, MeasurePartition μ (Fin k))
    (hmono : Monotone fun n => generatedSigmaAlgebra μ (P n).2)
    (hgen : (⨆ n, generatedSigmaAlgebra μ (P n).2) = mX) :
    (ksEntropy μ T).toENNReal = ⨆ n, ENNReal.ofReal (ksEntropyPartition T (P n).2) := by
  refine le_antisymm ?_ (iSup_le fun n =>
    EReal.toENNReal_le_toENNReal (le_ksEntropy (T := T) (P n).2))
  rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_toENNReal (ksEntropy_nonneg ht)]
  refine iSup_le fun k => iSup_le fun Q => ?_
  have : Nonempty (Fin k) := Q.index_nonempty
  have hzero := tendsto_condEntropy_genJoin_seq_zero Q P hmono hgen
  have hlim := (tendsto_const_nhds (x := ksEntropyPartition T Q)).sub hzero
  rw [sub_zero] at hlim
  rw [← EReal.coe_toENNReal (EReal.coe_nonneg.mpr (ksEntropyPartition_nonneg ht Q)),
    EReal.coe_ennreal_le_coe_ennreal_iff, EReal.real_coe_toENNReal]
  refine le_of_tendsto' (ENNReal.tendsto_ofReal hlim) fun n => ?_
  exact le_iSup_of_le n (ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.mpr
    (ksEntropyPartition_le_add_condEntropy ht Q (P n).2)))

/-- The canonical sequence of entropy rates is increasing. -/
theorem monotone_ksEntropy_cgFin (ht : MeasurePreserving T μ μ) :
    Monotone fun n : ℕ => ENNReal.ofReal (ksEntropyPartition T (cgFin X μ n)) := by
  intro i j hij
  apply ENNReal.ofReal_le_ofReal
  apply ksEntropyPartition_mono_of_generatedSigmaAlgebra_le ht
  rw [generatedSigmaAlgebra_cgFin, generatedSigmaAlgebra_cgFin]
  exact generateFrom_countablePartition_monotone X hij

/-- One countable sequence suffices for the supremum over all finite partitions. -/
theorem ksEntropy_toENNReal_eq_iSup_cgFin (ht : MeasurePreserving T μ μ) :
    (ksEntropy μ T).toENNReal = ⨆ n : ℕ, ENNReal.ofReal (ksEntropyPartition T (cgFin X μ n)) := by
  refine ksEntropy_toENNReal_eq_iSup_of_generating ht (fun n => ⟨_, cgFin X μ n⟩) ?_ ?_
  · simp only [generatedSigmaAlgebra_cgFin]
    exact generateFrom_countablePartition_monotone X
  · simp only [generatedSigmaAlgebra_cgFin]
    exact iSup_generateFrom_countablePartition X

/-- Monotone convergence of the entropy rates, also for an infinite limit. -/
theorem tendsto_ksEntropy_cgFin (ht : MeasurePreserving T μ μ) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (ksEntropyPartition T (cgFin X μ n)))
      atTop (𝓝 (ksEntropy μ T).toENNReal) := by
  rw [ksEntropy_toENNReal_eq_iSup_cgFin ht]
  exact tendsto_atTop_iSup (monotone_ksEntropy_cgFin ht)

end LedrappierYoung
