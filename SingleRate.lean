import GeometricBound
import BallComparison
import BothTimes
import SlowSequence

/-!
# An exact conditional dimension theorem at one uniform scale

The same constant ρ controls both the contraction of backward-close pairs
and the forward Lipschitz bound. No entropy, cylinder estimate or conditional
dimension is an input. All distances are ambient. The result concerns
conditional probabilities of the past partition constructed here.
-/

open MeasureTheory Filter Set Metric ErgodicTheory.Entropy
open SmoothDynamics SmoothDynamics.Subordinate SmoothDynamics.GrowthTransport
open SmoothDynamics.LocalDimension
open InvariantGraphs.PartitionBridge InvariantGraphs.RateBridge

namespace InvariantGraphs.SingleRate

variable {X : Type} [MetricSpace X] [CompactSpace X] [mX : MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ X} {ε ρ : ℝ}

/-- Existence of a subordinate generating partition whose conditional measures
are exact dimensional with dimension equal to KS entropy divided by −log ρ. -/
theorem exists_exact (hT : Ergodic T μ) (hε : 0 < ε) (hρ : 0 < ρ) (hlt : ρ < 1)
    (hfwd : ∀ x y, ρ * dist (T x) (T y) ≤ dist x y)
    (hc : ContractsPast T ε ρ) :
    ∃ (L : Label X) (h : ℝ), (h : EReal) = ksEntropy μ T ∧
      ObservationData μ T L h ∧ LocallySubordinate μ T ε ρ L.l ∧
      ∀ᵐ x ∂μ, HasLocalDimension (L.law μ x) x (h / -Real.log ρ) := by
  have hf := hT.toMeasurePreserving
  have hi := GeometricBound.inverse_measurable hf.measurable
  let e : X ≃ᵐ X := ⟨T, hf.measurable, hi⟩
  have hi' : MeasurePreserving T.symm μ μ := MeasurePreserving.symm e hf
  obtain ⟨w, hw, hw', hsum, hw0⟩ := exists_slow
  obtain ⟨k, a, ha, hdiam, hclear⟩ := both_times hf hi' hε hρ hlt hw hsum
  let L := pastLabel T hi ha
  let h := pastEntropy μ hf.measurable ha
  have ho : ObservationData μ T L h := past_observation hf.measurable hi ha MeasurableSet.univ
    (ae_of_all _ fun _ => mem_univ _) (names_injective hρ.le hlt hc hdiam).injOn
  refine ⟨L, h, (Terminal.terminal_observation hf hi ha ho).1, ho, ?_, ?_⟩
  · filter_upwards [hclear] with x hx
    obtain ⟨δ, hd, hb⟩ := hx.2
    exact ⟨δ, hd, plaque_subset_atom hρ hb, atom_subset_plaque hc hdiam x⟩
  · have hm := ConcreteEntropy.OneStep.rate hT L.meas ho.inc ho.step
    have hχ : 0 < -Real.log ρ := neg_pos.mpr (Real.log_neg hρ hlt)
    suffices H : SetRates μ L (-Real.log ρ) h from H.dimension hχ
    filter_upwards [hm, hclear] with x hx hclearx
    obtain ⟨δ, hd⟩ := hclearx.1
    let r n := min δ ε * w n * ρ ^ n
    let s (n : ℕ) := ε * ρ ^ n
    refine ⟨r, s, ConditionalCylinder.atom T L.l x, ?_, ?_, hx, ?_⟩
    · simpa only [r, zero_add, neg_neg] using
        ((hasRate_const (lt_min hd.1 hε)).mul hw0).mul (pow_rate hρ)
    · simpa only [s, zero_add, neg_neg] using (hasRate_const hε).mul (pow_rate hρ)
    · filter_upwards [hsum.tendsto_atTop_zero.eventually_lt_const zero_lt_one] with n hn
      obtain ⟨hl, hu⟩ := inclusions hρ hlt hfwd hc hdiam hw hw' hd n
      have he : min δ ε * w n ≤ ε :=
        (mul_le_of_le_one_right (lt_min hd.1 hε).le hn.le).trans (min_le_right _ _)
      exact ⟨mul_le_mul_of_nonneg_right he (pow_nonneg hρ.le _), hl,
        inter_subset_left.trans hu⟩

end InvariantGraphs.SingleRate
