import LedrappierYoung.KernelOverlap
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Comparing observations under absolute continuity

On each coarse atom first sample from the reference law. The integral
bound on the likelihood ratio and Borel–Cantelli give an eventual
quadratic comparison. Absolute continuity transfers this event back
to the true conditional law without any uniform bound on its density.
-/

open MeasureTheory ProbabilityTheory Filter Set InvariantGraphs
open SmoothDynamics.ConditionalPlaques
open scoped ENNReal

namespace LedrappierYoung

variable {X : Type} [mX : MeasurableSpace X] {μ : Measure X}

/-- A uniform first-moment bound gives an eventual quadratic bound.
The denominator may vanish, using extended nonnegative division. -/
theorem ae_le_of_lintegral_ratio_le {p q : ℕ → X → ℝ≥0∞}
    (hp : ∀ n, Measurable (p n)) (hq : ∀ n, Measurable (q n))
    (hfin : ∀ n x, q n x ≠ ∞)
    (h : ∀ n, (∫⁻ x, p n x / q n x ∂μ) ≤ 1) :
    ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, (p n x).toReal ≤ ((n : ℝ) + 1)^2 * (q n x).toReal := by
  let t (n : ℕ) := ((n : ℝ) + 1)^2
  have ht (n) : 0 < t n := by unfold t; positivity
  let B (n : ℕ) := {x | ENNReal.ofReal (t n) < p n x / q n x}
  have hB (n) : MeasurableSet (B n) := by
    have hr : Measurable (fun x => p n x / q n x) := by
      simp only [div_eq_mul_inv]
      exact (hp n).mul (hq n).inv
    exact measurableSet_lt measurable_const hr
  have hle (n) : μ (B n) ≤ ENNReal.ofReal (1 / t n) := by
    rw [ENNReal.ofReal_div_of_pos (ht n), ENNReal.ofReal_one]
    apply (ENNReal.le_div_iff_mul_le (Or.inr one_ne_zero) (Or.inr ENNReal.one_ne_top)).mpr
    rw [mul_comm, ← lintegral_indicator_const (hB n)]
    refine le_trans (lintegral_mono ?_) (h n)
    intro x
    by_cases hx : x ∈ B n
    · rw [indicator_of_mem hx]
      exact le_of_lt hx
    · rw [indicator_of_notMem hx]
      exact bot_le
  have hs : Summable (fun n : ℕ => 1 / t n) := by
    simpa only [t, Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  have hsum : (∑' n, μ (B n)) ≠ ∞ :=
    ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (tsum_le_tsum hle)
  filter_upwards [ae_eventually_notMem hsum] with x hx
  filter_upwards [hx] with n hn
  have hr : p n x / q n x ≤ ENNReal.ofReal (t n) := le_of_not_gt hn
  have hm := (ENNReal.div_le_iff_le_mul (Or.inr ENNReal.ofReal_ne_top)
    (Or.inl (hfin n x))).mp hr
  have hb := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin n x)) hm
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (ht n).le] at hb
  exact hb

variable {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y]

/-- Measurability of the observed fibre mass for a reference kernel. -/
theorem measurable_fibre_mass {A : MeasurableSpace X} (hA : A ≤ mX)
    (κ : @Kernel X X A mX) [IsMarkovKernel κ] {b : X → Y} (hb : Measurable b) :
    Measurable fun x => κ x {y | b y = b x} := by
  have he : MeasurableSet {z : X × X | b z.2 = b z.1} :=
    measurableSet_eq_fun (hb.comp measurable_snd) (hb.comp measurable_fst)
  exact Kernel.measurable_kernel_prodMk_left (κ := κ.comap id (measurable_id'' hA)) he

private theorem ae_fixed_likelihood (α ν : Measure X)
    [IsProbabilityMeasure α] [IsProbabilityMeasure ν] {b : ℕ → X → Y}
    (hb : ∀ n, Measurable (b n)) :
    ∀ᵐ x ∂α, ∀ᶠ n : ℕ in atTop, ν.real {y | b n y = b n x} ≤
      ((n : ℝ) + 1)^2 * α.real {y | b n y = b n x} := by
  have hm (ρ : Measure X) [IsProbabilityMeasure ρ] (n : ℕ) :
      Measurable fun x => ρ {y | b n y = b n x} := by
    have he : MeasurableSet {z : X × X | b n z.2 = b n z.1} :=
      measurableSet_eq_fun ((hb n).comp measurable_snd) ((hb n).comp measurable_fst)
    exact measurable_measure_prodMk_left (ν := ρ) he
  refine ae_le_of_lintegral_ratio_le (hm ν) (hm α) (fun _ _ => measure_ne_top _ _) ?_
  intro n
  simpa only [univ_inter, measure_univ] using
    lintegral_fibre_ratio_le_aux α ν (hb n) MeasurableSet.univ

/-- If the true conditional laws are absolutely continuous with respect
to the reference laws, every measurable sequence of observations obeys
the reverse likelihood bound at almost every observed point. -/
theorem ae_absolute_likelihood [StandardBorelSpace X] [IsProbabilityMeasure μ]
    {L : Label X} (κ : @Kernel X X L.alg mX) [IsMarkovKernel κ] {b : ℕ → X → Y}
    (hb : ∀ n, Measurable (b n)) (hac : ∀ᵐ x ∂μ, L.law μ x ≪ κ x) :
    ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, (L.law μ x).real {y | b n y = b n x} ≤
      ((n : ℝ) + 1)^2 * (κ x).real {y | b n y = b n x} := by
  let P (n : ℕ) (x : X) := (L.law μ x).real {y | b n y = b n x} ≤
    ((n : ℝ) + 1)^2 * (κ x).real {y | b n y = b n x}
  have hm (n) : MeasurableSet {x | P n x} :=
    measurableSet_le (measurable_fibre_mass L.le (condExpKernel μ L.alg) (hb n)).ennreal_toReal
      ((measurable_fibre_mass L.le κ (hb n)).ennreal_toReal.const_mul _)
  have hP : MeasurableSet {x | ∀ᶠ n in atTop, P n x} := by
    have he : {x | ∀ᶠ n in atTop, P n x} = ⋃ N : ℕ, ⋂ n ≥ N, {x | P n x} := by
      ext x
      simp [eventually_atTop]
    rw [he]
    exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun n =>
      MeasurableSet.iInter fun _ => hm n
  let K := (condExpKernel μ L.alg).comap id (measurable_id'' L.le)
  have hK : K ∘ₘ μ = μ := by
    ext s hs
    rw [Measure.bind_apply hs K.aemeasurable]
    exact (L.disintegration μ).total s hs
  have ha : ∀ᵐ x ∂μ, ∀ᵐ y ∂K x, ∀ᶠ n in atTop, P n y := by
    filter_upwards [hac, ae_same_label (μ := μ) L.meas] with x hx hsame
    let : IsProbabilityMeasure (L.law μ x) := by unfold Label.law; infer_instance
    have he := (ae_fixed_likelihood (κ x) (L.law μ x) hb).filter_mono hx.ae_le
    filter_upwards [he, hsame] with y hy hyx
    have hk : κ y = κ x := by
      ext s hs
      exact (κ.measurable_coe hs).factorsThrough hyx
    unfold P
    rw [hk, L.constant μ y x hyx]
    exact hy
  have h := Measure.ae_comp_of_ae_ae (κ := K) hP ha
  rw [hK] at h
  exact h

end LedrappierYoung
