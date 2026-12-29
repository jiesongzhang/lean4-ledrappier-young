import LedrappierYoung.ReferenceRate
import LedrappierYoung.AbsoluteLikelihood
import LedrappierYoung.ChartCompare

/-!
# Entropy and absolute continuity relative to a reference family

Comparing the probabilities of the future cylinders gives an entropy
upper bound. Under absolute continuity the reverse comparison holds
almost surely as well. At equality the entire disintegration agrees
with the reference family.
-/

open MeasureTheory ProbabilityTheory Filter Set InvariantGraphs
open SmoothDynamics.GrowthTransport SmoothDynamicsErgodic
open scoped ENNReal

namespace LedrappierYoung

section
variable {X Y : Type} [mX : MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] {μ : Measure X} [IsProbabilityMeasure μ]
    {L : Label X}

theorem ae_reference_likelihood (κ : @Kernel X X L.alg mX) [IsMarkovKernel κ]
    {b : ℕ → X → Y} (hb : ∀ n, Measurable (b n)) :
    ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, (κ x).real {y | b n y = b n x} ≤
      ((n : ℝ) + 1)^2 * (L.law μ x).real {y | b n y = b n x} := by
  refine ae_le_of_lintegral_ratio_le (μ := μ)
    (fun n => measurable_fibre_mass (κ.comap id (measurable_id'' L.le)) (hb n))
    (fun n => measurable_fibre_mass ((condExpKernel μ L.alg).comap id (measurable_id'' L.le)) (hb n))
    (fun _ _ => by unfold Label.law; exact measure_ne_top _ _) ?_
  intro n
  have h := lintegral_fibre_ratio_le (μ := μ) (L := L) κ (hb n) MeasurableSet.univ
  simp only [univ_inter, measure_univ, lintegral_const, mul_one] at h
  exact h

end

variable {X : Type} [MetricSpace X] [mX : MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X} {L : Label X} {h : ℝ}
    {κ : @Kernel X X L.alg mX} [IsMarkovKernel κ]

/-- Neither a bounded density nor integrability of its logarithm is
imposed in the absolute continuity criterion. -/
theorem ReferenceLaw.entropy_ac (R : ReferenceLaw μ T L κ) (ht : Ergodic T μ)
    (hinc : L.alg ≤ MeasurableSpace.comap T L.alg)
    (hs : ConcreteEntropy.OneStep L.alg μ T h)
    {J g : X → ℝ} (hJ : Integrable J μ) (hg : Measurable g)
    (hcost : ∀ᵐ x ∂μ, Real.log ((κ x).real {y | L.l (T y) = L.l (T x)}) =
      -J x + g (T x) - g x) :
    h ≤ (∫ x, J x ∂μ) ∧
    (h = (∫ x, J x ∂μ) ↔ ∀ᵐ x ∂μ, L.law μ x ≪ κ x) ∧
    (h = (∫ x, J x ∂μ) ↔ ∀ᵐ x ∂μ, κ x = L.law μ x) := by
  have hiff := R.entropy_iff ht.toMeasurePreserving hs hJ hg hcost
  obtain ⟨hi, he⟩ := log_cost_of_measurable_normalizer
    (q := fun x => (κ x).real {y | L.l (T y) = L.l (T x)})
    ht.toMeasurePreserving hJ hg (ae_of_all _ fun _ => ⟨measureReal_nonneg, measureReal_le_one⟩) hcost
  have hr := R.rate ht hinc hi he
  have hp := ConcreteEntropy.OneStep.rate ht L.meas hinc hs
  have hb (n : ℕ) : Measurable (L.l ∘ (T^[n])) := L.meas.comp (T.measurable.iterate n)
  have hle : h ≤ ∫ x, J x ∂μ := by
    obtain ⟨x, hx, hy, hz⟩ :=
      (hr.and (hp.and (ae_reference_likelihood (L := L) (μ := μ) κ hb))).exists
    exact neg_le_neg_iff.mp (hx.le_of_tempered hy polynomial_loss_rate hz)
  refine ⟨hle, ⟨fun hh => ?_, fun hac => le_antisymm hle ?_⟩, hiff⟩
  · filter_upwards [hiff.mp hh] with x hx
    rw [hx]
  · obtain ⟨x, hx, hy, hz⟩ :=
      (hr.and (hp.and (ae_absolute_likelihood (L := L) κ hb hac))).exists
    exact neg_le_neg_iff.mp (hy.le_of_tempered hx polynomial_loss_rate hz)

end LedrappierYoung
