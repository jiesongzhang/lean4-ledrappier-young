import LedrappierYoung.Separation

/-!
# Probability tables for finite observations

A single table of conditional probabilities predicts the observed symbols along
typical orbits. Its product has logarithmic rate equal to the negative one-step
conditional entropy, even when the process has temporal dependence.
-/

open MeasureTheory ProbabilityTheory Filter
open ErgodicTheory.Entropy ErgodicTheory.Krieger
open InvariantGraphs InvariantGraphs.PartitionBridge
open SmoothDynamics.ConditionalPlaques SmoothDynamics.GrowthTransport SmoothDynamicsErgodic

namespace LedrappierYoung

variable {X : Type} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : X → X}

/-- Predict `P` using only the simultaneous observation `R`. The kernel is
constant on every fibre of `R`, so any representative gives the same row.
Unused rows can be taken from an arbitrary point. -/
theorem symbol_weight (ht : Ergodic T μ) (R P : Block X) :
    ∃ w : R.I → P.I → ℝ, (∀ r i, 0 ≤ w r i) ∧ (∀ r, ∑ i, w r i ≤ 1) ∧
      ∀ᵐ x ∂μ, HasRate (fun n => ∏ j ∈ Finset.range n,
        w (R.read (T^[j] x)) (P.read (T^[j] x)))
        (-condEntropy μ (generatedSigmaAlgebra μ (symbolPartition μ R.meas))
          (symbolPartition μ P.meas).cells) := by
  let _ := nonempty_of_isProbabilityMeasure μ
  let κ := condExpKernel μ (R.space.comap R.read)
  let w (r : R.I) (i : P.I) := (κ (Function.invFun R.read r)).real (P.read ⁻¹' {i})
  refine ⟨w, fun _ _ => measureReal_nonneg, fun r => ?_, ?_⟩
  · have h := sum_measureReal_preimage_singleton (μ := κ (Function.invFun R.read r))
      Finset.univ (f := P.read) (fun i _ => P.meas (measurableSet_singleton i))
    exact h.le.trans measureReal_le_one
  have hσ : generatedSigmaAlgebra μ (symbolPartition μ R.meas) = R.space.comap R.read :=
    symbol_alg R.meas
  rw [hσ]
  have he (x : X) : w (R.read x) (P.read x) = (κ x).real {y | P.read y = P.read x} := by
    have hk : κ (Function.invFun R.read (R.read x)) = κ x :=
      condExpKernel_constant R.read _ x Function.apply_invFun_apply
    unfold w
    rw [hk]
    rfl
  have hpos : ∀ᵐ x ∂μ, 0 < w (R.read x) (P.read x) := by
    have h := ae_all_iff.mpr fun i => ae_pos_on_set (μ := μ) R.meas.comap_le
      (P.meas (measurableSet_singleton i))
    filter_upwards [h] with x hx
    rw [he]
    exact ENNReal.toReal_pos (hx (P.read x) rfl).ne' (measure_ne_top _ _)
  have hinfo : (fun x => -Real.log (w (R.read x) (P.read x))) =
      condInfoFun (𝒜 := R.space.comap R.read) (symbolPartition μ P.meas) := by
    rw [← symbol_info P.meas]
    funext x
    rw [he]
  have hb := ErgodicTheory.tendsto_birkhoffAverage_ae_integral ht
    (integrable_condInfoFun R.meas.comap_le (symbolPartition μ P.meas))
  rw [integral_condInfoFun_eq_condEntropy R.meas.comap_le, ← hinfo] at hb
  have hp := ae_all_iff.mpr fun j : ℕ =>
    (ht.toMeasurePreserving.iterate j).quasiMeasurePreserving.ae hpos
  filter_upwards [hp, hb] with x hx havg
  refine ⟨Eventually.of_forall fun n => Finset.prod_pos fun j _ => hx j, havg.neg.congr' ?_⟩
  filter_upwards with n
  rw [Real.log_prod fun j _ => (hx j).ne']
  simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, Finset.sum_neg_distrib, mul_neg, neg_neg]

/-- A constant conditioning symbol gives a product whose logarithmic
rate is the negative Shannon entropy of a single observation. -/
theorem symbol_weight_free (ht : Ergodic T μ) (P : Block X) :
    ∃ w : P.I → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i ≤ 1) ∧
      ∀ᵐ x ∂μ, HasRate (fun n => ∏ j ∈ Finset.range n, w (P.read (T^[j] x)))
        (-entropy μ (symbolPartition μ P.meas).cells) := by
  let R : Block X :=
    ⟨Unit, inferInstance, inferInstance, inferInstance, fun _ => (), measurable_const⟩
  obtain ⟨w, hw, hs, hr⟩ := symbol_weight ht R P
  have hσ : generatedSigmaAlgebra μ (symbolPartition μ R.meas) = ⊥ :=
    (symbol_alg R.meas).trans (MeasurableSpace.comap_const ())
  rw [hσ, condEntropy_bot (symbolPartition μ P.meas).measurable] at hr
  exact ⟨w (), hw (), hs (), hr⟩

end LedrappierYoung
