import LedrappierYoung.ZeroDrift
import LedrappierYoung.OverlapEntropy
import LedrappierYoung.ExpVolume

/-!
# The mass of a cylinder at selected return times

When entropy saturates the integral of J, log conditional mass plus
the sum of J has zero drift. Recurrence gives a bounded additive error,
as opposed to an error proportional to the return time.
-/

open MeasureTheory Filter Set InvariantGraphs SmoothDynamics.ConditionalCylinder
open scoped ENNReal

namespace LedrappierYoung

variable {X : Type} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : X ≃ᵐ X} {B : Set X} {J : X → ℝ}
    {L : Label X} {h : ℝ}

theorem cylinder_returns (ht : Ergodic T μ) (hinc : L.alg ≤ MeasurableSpace.comap T L.alg)
    (hs : ConcreteEntropy.OneStep L.alg μ T h) (hi : Integrable J μ) (he : h = ∫ x, J x ∂μ)
    (hm : MeasurableSet B) (hp : 0 < μ B) :
    ∀ᵐ x ∂μ, ∃ C : ℝ, ∃ᶠ n : ℕ in atTop, T^[n] x ∈ B ∧
      0 < L.law μ x (atom T L.l x n) ∧
      L.law μ x (atom T L.l x n) ≤ evol (C - birkhoffSum T J n x) := by
  let p (x : X) := mass μ T L.l x 1
  have hstep : (∀ᵐ x ∂μ, 0 < p x) ∧ Integrable (fun x => Real.log (p x)) μ ∧
      (∫ x, Real.log (p x) ∂μ) = -h :=
    hs.information L.le (L.meas.comp T.measurable) MeasurableSpace.comap_comp.symm
  let g (x : X) := Real.log (p x) + J x
  have hg : (∫ x, g x ∂μ) = 0 := by
    unfold g
    rw [integral_add hstep.2.1 hi, hstep.2.2, he, neg_add_cancel]
  have hret := zero_drift ht (hstep.2.1.add hi) hg hm hp
  have hall := ae_all_iff.mpr fun n : ℕ =>
    (ht.toMeasurePreserving.iterate n).quasiMeasurePreserving.ae hstep.1
  filter_upwards [hret, hall, ae_product ht.toMeasurePreserving L.meas hinc] with x hx hx' hprod
  obtain ⟨C, hC⟩ := hx
  refine ⟨C, hC.mono fun n hn => ⟨hn.1, ?_, ?_⟩⟩
  · have hpos : 0 < mass μ T L.l x n := by
      rw [hprod]
      exact Finset.prod_pos fun i _ => hx' i
    exact (ENNReal.toReal_pos_iff.mp hpos).1
  · have hl : Real.log (mass μ T L.l x n) ≤ C - birkhoffSum T J n x := by
      rw [hprod, Real.log_prod (fun i _ => (hx' i).ne'), le_sub_iff_add_le, birkhoffSum,
        ← Finset.sum_add_distrib]
      exact hn.2
    have hpos : 0 < mass μ T L.l x n := by
      rw [hprod]
      exact Finset.prod_pos fun i _ => hx' i
    have hle := ENNReal.ofReal_le_ofReal ((Real.log_le_iff_le_exp hpos).mp hl)
    change ENNReal.ofReal (L.law μ x (atom T L.l x n)).toReal ≤ _ at hle
    have hfin : L.law μ x (atom T L.l x n) ≠ ∞ := by unfold Label.law; exact measure_ne_top _ _
    rwa [ENNReal.ofReal_toReal hfin] at hle

end LedrappierYoung
