import LedrappierYoung.ClearAll
import LedrappierYoung.PastCover
import LedrappierYoung.SymbolWeight
import Terminal

/-!
# Exponential backward asymptotic pairs in a system of zero entropy

An observation of zero entropy is predictable from its entire past.
A countable family of fine observations with slow boundary widths suffices
for all positive rates simultaneously, without ergodicity or smoothness.
-/

open MeasureTheory ProbabilityTheory Filter Set ErgodicTheory.Entropy ErgodicTheory.Krieger
open InvariantGraphs InvariantGraphs.PartitionBridge InvariantGraphs.RateBridge
open SmoothDynamics.GrowthTransport SmoothDynamics.Subordinate SmoothDynamics.FastLeaves
open SmoothDynamics.ConditionalPlaques SmoothDynamicsErgodic

namespace LedrappierYoung

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X ≃ X}

section Prediction

variable [StandardBorelSpace X] {I : Type} [Fintype I] [MeasurableSpace I]
  [StandardBorelSpace I] {a : X → I}

/-- The conditional law over the past gives the actual next symbol
probability one. The positivity step rules out the convention log 0 = 0. -/
theorem next_symbol_certain (ht : MeasurePreserving T μ μ) (hi : Measurable T.symm)
    (hz : ksEntropy μ T = 0) (ha : Measurable a) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂(condExpKernel μ (pastAlg T a) x), a (T y) = a (T x) := by
  have hA := (measurable_past hi ha).comap_le
  have h := PartialEntropy.oneStep_le_ksEntropy hA (increasing T a) ht
    (past_step ht.measurable hi ha)
  rw [hz, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h
  have he : pastEntropy μ ht.measurable ha = 0 := h.antisymm condEntropy_nonneg
  let P := symbolPartition μ (ha.comp ht.measurable)
  have hint : ∫ x, condInfoFun (𝒜 := pastAlg T a) P x ∂μ = 0 := by
    rw [integral_condInfoFun_eq_condEntropy hA]
    exact he
  have hzero := (integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ (condInfoFun_nonneg P)) (integrable_condInfoFun hA P)).mp hint
  unfold P at hzero
  rw [← symbol_info] at hzero
  have hp := ae_all_iff.mpr fun i : I => ae_pos_on_set (μ := μ) hA
    ((ha.comp ht.measurable) (measurableSet_singleton i))
  filter_upwards [hzero, hp] with x hx hpos
  let s := (a ∘ T) ⁻¹' {a (T x)}
  let ν := condExpKernel μ (pastAlg T a) x
  have hν : 0 < ν.real s := ENNReal.toReal_pos (hpos (a (T x)) rfl).ne' (measure_ne_top _ _)
  change -Real.log (ν.real s) = 0 at hx
  apply ae_iff.mpr
  apply (prob_compl_eq_zero_iff (μ := ν) ((ha.comp ht.measurable)
    (measurableSet_singleton (a (T x))))).mpr
  apply (ENNReal.toReal_eq_one_iff _).mp
  exact ((Real.log_eq_zero.mp (neg_eq_zero.mp hx)).resolve_left hν.ne').resolve_right
    (ne_of_gt ((neg_lt_zero.mpr zero_lt_one).trans hν))

/-- Propagate equality of the remote past to time zero by predicting
one symbol at a time, starting from a common infinite tail. -/
theorem remote_past_determines_present (ht : MeasurePreserving T μ μ)
    (hi : MeasurePreserving T.symm μ μ) (hz : ksEntropy μ T = 0) (ha : Measurable a) :
    ∃ U : Set X, (∀ᵐ x ∂μ, x ∈ U) ∧ ∀ x ∈ U, ∀ y ∈ U,
      (∀ᶠ n : ℕ in atTop, a (T.symm^[n] x) = a (T.symm^[n] y)) → a x = a y := by
  have hp := next_symbol_certain ht hi.measurable hz ha
  have hall := ae_all_iff.mpr fun n : ℕ => (hi.iterate n).quasiMeasurePreserving.ae hp
  let U := {x | ∀ n : ℕ, ∀ᵐ y ∂(condExpKernel μ (pastAlg T a) (T.symm^[n] x)),
    a (T y) = a (T (T.symm^[n] x))}
  refine ⟨U, hall, ?_⟩
  intro x hx y hy h
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  induction N with
  | zero => exact hN 0 le_rfl
  | succ n ih =>
    apply ih
    intro j hj
    rcases hj.eq_or_lt with rfl | hlt
    · have he : past T a (T.symm^[n+1] x) = past T a (T.symm^[n+1] y) := by
        funext m
        change a (T.symm^[m] (T.symm^[n+1] x)) = a (T.symm^[m] (T.symm^[n+1] y))
        simpa only [Function.iterate_add_apply] using hN (m + (n + 1)) (by omega)
      have h1 := hx (n+1)
      have h2 := hy (n+1)
      have hk := condExpKernel_constant (μ := μ) (past T a) _ _ he
      unfold pastAlg at h1 h2
      rw [hk] at h1
      obtain ⟨z, hz₁, hz₂⟩ := (h1.and h2).exists
      simpa only [Function.iterate_succ_apply', Equiv.apply_symm_apply] using hz₁.symm.trans hz₂
    · exact hN j hlt

end Prediction

variable [MetricSpace X] [CompactSpace X] [BorelSpace X]

private theorem fast_dist_lt (ht : MeasurePreserving T μ μ)
    (hi : MeasurePreserving T.symm μ μ) (hz : ksEntropy μ T = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set X, (∀ᵐ x ∂μ, x ∈ U) ∧ ∀ x ∈ U, ∀ y ∈ U,
      ∀ b : ℝ, 0 < b → y ∈ leaf T b x → dist x y < ε := by
  obtain ⟨w, hw, _, hs, hr⟩ := SingleRate.exists_slow
  obtain ⟨k, a, ha, hf, hc⟩ := SingleRate.both_times (T := T.symm) (ρ := 1 / 2)
    hi ht hε (by norm_num) (by norm_num) hw hs
  obtain ⟨U, hu, hpred⟩ := remote_past_determines_present ht hi hz ha
  let V := {x | ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, ∀ y, dist (T.symm^[n] x) y < δ * w n →
    a (T.symm^[n] x) = a y}
  have hv : ∀ᵐ x ∂μ, x ∈ V := hc.mono fun _ h => h.1
  refine ⟨U ∩ V, hu.and hv, fun x hx y hy b hb hxy => hf x y (hpred x hx.1 y hy.1 ?_)⟩
  obtain ⟨δ, hδ, hclear⟩ := hx.2
  obtain ⟨r, hbr, C, _, hC⟩ := mem_iff_exp_bound.mp hxy
  have hlim := (rate_div (scale_rate (-r)) hr).tendsto_zero
    (sub_neg.mpr (neg_lt_zero.mpr (hb.trans hbr)))
  filter_upwards [hC, (hlim.const_mul C).eventually_lt_const
    (show C * 0 < δ by simpa)] with n hn hn'
  apply hclear
  apply hn.trans_lt
  rw [mul_comm (-r), ← div_lt_iff₀ (hw n), mul_div_assoc]
  exact hn'

/-- On a single invariant conull set, all positive-rate backward
asymptotic classes are singletons. The second point is arbitrary
in this set, including points on leaves of ambient measure zero. -/
theorem zero_entropy_fast_singletons (ht : MeasurePreserving T μ μ)
    (hi : MeasurePreserving T.symm μ μ) (hz : ksEntropy μ T = 0) :
    ∃ Y : Set X, MeasurableSet Y ∧ (∀ᵐ x ∂μ, x ∈ Y) ∧ (∀ x, T x ∈ Y ↔ x ∈ Y) ∧
      ∀ x ∈ Y, ∀ y ∈ Y, ∀ b : ℝ, 0 < b → y ∈ leaf T b x → x = y := by
  choose U hu h using fun n : ℕ => fast_dist_lt ht hi hz
    (show 0 < 1 / ((n : ℝ) + 1) by positivity)
  have hall := ae_all_iff.mpr hu
  obtain ⟨N, hN, hm, hn⟩ := exists_measurable_superset_of_null (ae_iff.mp hall)
  obtain ⟨Y, hy, hy', hsub, hinv⟩ := invariant_core ht hi hm.compl
    (measure_eq_zero_iff_ae_notMem.mp hn)
  have hall' (x) (hx : x ∈ Y) : ∀ n, x ∈ U n := by
    by_contra hnot
    exact hsub hx (hN hnot)
  refine ⟨Y, hy, hy', hinv, fun x hx y hy b hb hxy => dist_le_zero.mp ?_⟩
  exact ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun n =>
    (h n x (hall' _ hx n) y (hall' _ hy n) b hb hxy).le

end LedrappierYoung
