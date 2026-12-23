import SmoothDynamics.ConditionalTower
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Conditional likelihood under refinement

For any finite observation, the probability that revealing extra information
lowers the conditional probability of the observed symbol by a factor greater
than `C` is at most `1 / C`. The estimate is independent of the alphabet size.
It applies simultaneously at all sufficiently large times with a polynomial
loss, even when the observations and both conditioning algebras vary.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace LedrappierYoung

variable {X : Type} {A B : MeasurableSpace X} [mX : MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]

private theorem likelihood_cell (hab : A ≤ B) (hb : B ≤ mX)
    {s : Set X} (hs : MeasurableSet s) {C : ℝ} (hC : 0 ≤ C) :
    C * μ.real (s ∩ {x | C * (condExpKernel μ B x).real s < (condExpKernel μ A x).real s})
      ≤ μ.real s := by
  let t := {x | C * (condExpKernel μ B x).real s < (condExpKernel μ A x).real s}
  have ha := hab.trans hb
  have hA := measurable_condExpKernel (μ := μ) (m := A) hs
  have hB := measurable_condExpKernel (μ := μ) (m := B) hs
  have ht : MeasurableSet[B] t :=
    measurableSet_lt (hB.ennreal_toReal.const_mul C) ((hA.mono hab le_rfl).ennreal_toReal)
  have H : ENNReal.ofReal C * μ (s ∩ t) ≤ μ s := by
    calc
      _ = ∫⁻ x in t, ENNReal.ofReal C * condExpKernel μ B x s ∂μ.trim hb := by
        rw [lintegral_const_mul _ hB, ← Measure.bind_apply hs (condExpKernel μ B).aemeasurable,
          SmoothDynamics.ConditionalTower.comp_restrict_trim hb ht, Measure.restrict_apply hs]
      _ ≤ ∫⁻ x in t, condExpKernel μ A x s ∂μ.trim hb := by
        refine setLIntegral_mono (hA.mono hab le_rfl) fun x hx => ?_
        apply (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (measure_ne_top _ _)) (measure_ne_top _ _)).mp
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC]
        exact le_of_lt hx
      _ ≤ ∫⁻ x, condExpKernel μ A x s ∂μ.trim hb := setLIntegral_le_lintegral _ _
      _ = μ s := by
        rw [lintegral_trim hb (hA.mono hab le_rfl), ← lintegral_trim ha hA,
          ← Measure.bind_apply hs (condExpKernel μ A).aemeasurable, condExpKernel_comp_trim]
  have H' := ENNReal.toReal_mono (measure_ne_top _ _) H
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] at H'
  exact H'

/-- Refinement rarely reduces the probability of the observed symbol by a large factor. -/
theorem likelihood_bound {I : Type} [Fintype I] {p : X → I}
    (hp : ∀ i, MeasurableSet {y | p y = i})
    (hab : A ≤ B) (hb : B ≤ mX) {C : ℝ} (hC : 0 < C) :
    μ.real {x | C * (condExpKernel μ B x).real {y | p y = p x} <
      (condExpKernel μ A x).real {y | p y = p x}} ≤ 1 / C := by
  let E i := {y | p y = i}
  let D i := E i ∩ {x | C * (condExpKernel μ B x).real (E i) <
    (condExpKernel μ A x).real (E i)}
  refine (le_div_iff₀' hC).mpr ?_
  calc
    _ ≤ C * μ.real (⋃ i, D i) := mul_le_mul_of_nonneg_left
      (measureReal_mono fun x hx => mem_iUnion.mpr ⟨p x, rfl, hx⟩) hC.le
    _ ≤ C * ∑ i, μ.real (D i) :=
      mul_le_mul_of_nonneg_left (measureReal_iUnion_fintype_le D) hC.le
    _ = ∑ i, C * μ.real (D i) := Finset.mul_sum ..
    _ ≤ ∑ i, μ.real (p ⁻¹' {i}) :=
      Finset.sum_le_sum fun i _ => likelihood_cell hab hb (hp i) hC.le
    _ = 1 := by
      rw [sum_measureReal_preimage_singleton Finset.univ (fun i _ => hp i)]
      simp [measureReal_def]

/-- A polynomial comparison for observations with time-dependent alphabets.
Neither an independence assumption nor a bound on the alphabet sizes is needed. -/
theorem ae_likelihood {I : ℕ → Type} [∀ n, Fintype (I n)] {p : ∀ n, X → I n}
    (hp : ∀ n i, MeasurableSet {y | p n y = i}) {A B : ℕ → MeasurableSpace X}
    (hab : ∀ n, A n ≤ B n) (hb : ∀ n, B n ≤ mX) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop, (condExpKernel μ (A n) x).real {y | p n y = p n x} ≤
      ((n : ℝ) + 1)^2 * (condExpKernel μ (B n) x).real {y | p n y = p n x} := by
  let bad (n : ℕ) := {x | ((n : ℝ) + 1)^2 *
    (condExpKernel μ (B n) x).real {y | p n y = p n x} <
    (condExpKernel μ (A n) x).real {y | p n y = p n x}}
  have hs : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1)^2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  have hsum : (∑' n, μ (bad n)) ≠ ∞ := by
    refine ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (tsum_le_tsum fun n => ?_)
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (bad n))]
    exact ENNReal.ofReal_le_ofReal (likelihood_bound (μ := μ) (p := p n) (C := ((n : ℝ) + 1)^2) (hp n) (hab n) (hb n) (by positivity))
  filter_upwards [ae_eventually_notMem hsum] with x hx
  exact hx.mono fun _ hn => le_of_not_gt hn

end LedrappierYoung
