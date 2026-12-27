import LedrappierYoung.InvariantFactor

/-!
# Averaging finite partition entropy rates over ergodic components

The cells of the finite partition are fixed across measures. A null set
for the original measure need not be null for every component. We only
need invariance of the component measures almost everywhere.
-/

open MeasureTheory Filter ErgodicTheory.Entropy ProbabilityTheory
open scoped Topology

namespace LedrappierYoung

variable {X ι : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X} [Fintype ι]

private theorem entropy_rate_bound (ht : MeasurePreserving T μ μ)
    (P : MeasurePartition μ ι) (n : ℕ) :
    ‖ksEntropySeq T P n / n‖ ≤ Real.log (Fintype.card ι) := by
  have : Nonempty ι := P.index_nonempty
  rw [Real.norm_eq_abs, abs_of_nonneg
    (div_nonneg (ksEntropySeq_nonneg T P n) (Nat.cast_nonneg n))]
  refine le_trans ?_ (entropy_le_log_card_partition P)
  rcases n.eq_zero_or_pos with h | h
  · rw [h, Nat.cast_zero, div_zero]
    exact entropy_nonneg μ _
  have hn : 0 < (n : ℝ) := by exact_mod_cast h
  rw [div_le_iff₀ hn, mul_comm]
  simpa only [nsmul_eq_mul] using ksEntropySeq_le_nsmul ht P n

variable [StandardBorelSpace X]

/-- A finite measurable partition with the same cells for all measures
has integrable component rates. Their mean is the original entropy rate. -/
theorem component_partition_rates (ht : MeasurePreserving T μ μ)
    (P : ∀ ν : Measure X, MeasurePartition ν ι)
    (hc : ∀ ν, (P ν).cells = (P μ).cells) :
    Integrable (fun x => ksEntropyPartition T (P (ergodicComponentKernel μ T x))) μ ∧
    ksEntropyPartition T (P μ) =
      ∫ x, ksEntropyPartition T (P (ergodicComponentKernel μ T x)) ∂μ := by
  let K := ergodicComponentKernel μ T
  let F := fun (n : ℕ) (x : X) => ksEntropySeq T (P (K x)) n / n
  let f := fun x : X => ksEntropyPartition T (P (K x))
  have hmp := ae_measurePreserving_ergodicComponentKernel ht
  have heq (n : ℕ) (x : X) :
      F n x = entropy (K x) (ksJoinCells (P μ).cells T n) / n := by
    simp only [F, ksEntropySeq, hc (K x)]
  have hm (n : ℕ) : AEStronglyMeasurable (F n) μ := by
    apply Measurable.aestronglyMeasurable
    rw [funext (heq n)]
    apply Measurable.div_const
    unfold entropy
    exact Finset.measurable_sum _ fun i _ =>
      Real.continuous_negMulLog.measurable.comp
        (K.measurable_coe ((ksJoin ht (P μ) n).measurable i)).ennreal_toReal
  have hb (n : ℕ) : ∀ᵐ x ∂μ, ‖F n x‖ ≤ Real.log (Fintype.card ι) :=
    hmp.mono fun x hx => entropy_rate_bound hx (P (K x)) n
  have htend : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x)) :=
    hmp.mono fun x hx => tendsto_ksEntropySeq hx (P (K x))
  constructor
  · apply Integrable.of_bound (aestronglyMeasurable_of_tendsto_ae atTop hm htend)
      (Real.log (Fintype.card ι))
    filter_upwards [htend, ae_all_iff.mpr hb] with x hx hbx
    exact le_of_tendsto' hx.norm hbx
  · rw [ksEntropyPartition_eq_cond_invariants ht]
    have hlim := tendsto_integral_of_dominated_convergence
      (fun _ => Real.log (Fintype.card ι)) hm (integrable_const _) hb htend
    have hblock (n : ℕ) :
        (∫ x, F n x ∂μ) = condKsEntropySeq (MeasurableSpace.invariants T) T (P μ) n / n := by
      rw [funext (heq n), integral_div]
      rfl
    simp_rw [hblock] at hlim
    exact tendsto_nhds_unique (tendsto_condKsEntropySeq
      (MeasurableSpace.invariants_le T) ht (comap_invariants_le T) (P μ)) hlim

end LedrappierYoung
