import LedrappierYoung.ReferenceLaw
import SmoothDynamics.ConditionalCylinder
import SmoothDynamics.GrowthTransport
import ErgodicTheory.Ergodic.Birkhoff

/-!
# Exponential rate of reference cylinder masses

An increasing label at time n determines the entire prefix. Restriction
to the first observed atom therefore gives a recursion for the reference
mass. Its logarithm is the Birkhoff sum of the one-step log mass.
-/

open MeasureTheory ProbabilityTheory Filter Set InvariantGraphs
open SmoothDynamics.ConditionalCylinder SmoothDynamics.GrowthTransport

namespace LedrappierYoung

variable {X : Type} [MetricSpace X] [mX : MeasurableSpace X]
    {μ : Measure X} {T : X ≃ᵐ X} {L : Label X} {κ : @Kernel X X L.alg mX}
    [IsMarkovKernel κ]

/-- The logarithmic chain rule holds for every length on a common conull set. -/
theorem ReferenceLaw.log_mass (R : ReferenceLaw μ T L κ) (ht : MeasurePreserving T μ μ)
    (hinc : L.alg ≤ MeasurableSpace.comap T L.alg) :
    ∀ᵐ x ∂μ, ∀ n : ℕ, 0 < (κ x).real (atom T L.l x n) ∧
      Real.log ((κ x).real (atom T L.l x n)) =
        birkhoffSum T (fun z => Real.log ((κ z).real {y | L.l (T y) = L.l (T z)})) n x := by
  let q (x : X) (n : ℕ) := (κ x).real (atom T L.l x n)
  have hstep : ∀ᵐ x ∂μ, ∀ n : ℕ, q x (n + 1) = q x 1 * q (T x) n := by
    filter_upwards [R.step] with x hx n
    have he := hx _ (measurableSet_atom T.measurable L.meas (T x) n)
    change κ x (atom T L.l x (n + 1) ∩ atom T L.l x 1) =
      κ (T x) (atom T L.l (T x) n) * κ x (atom T L.l x 1) at he
    rw [inter_eq_left.mpr (SmoothDynamics.ConditionalCylinder.antitone hinc x
      (Nat.succ_le_succ (Nat.zero_le n)))] at he
    unfold q Measure.real
    rw [he, ENNReal.toReal_mul, mul_comm]
  let g (x : X) := Real.log (q x 1)
  change ∀ᵐ x ∂μ, ∀ n : ℕ, 0 < q x n ∧ Real.log (q x n) = birkhoffSum T g n x
  refine ae_all_iff.mpr fun n => ?_
  induction n with
  | zero =>
    filter_upwards [R.fibre] with x hx
    have hzero : q x 0 = 1 := by
      have ha : atom T L.l x 0 =ᵐ[κ x] univ := by
        filter_upwards [hx] with y hy using iff_of_true hy (mem_univ _)
      exact (measureReal_congr ha).trans probReal_univ
    simp [hzero]
  | succ n ih =>
    filter_upwards [hstep, R.positive, ht.quasiMeasurePreserving.ae ih] with x hx hp hn
    change 0 < q x 1 at hp
    rw [hx n, Real.log_mul hp.ne' hn.1.ne', hn.2, birkhoffSum_succ_apply']
    exact ⟨mul_pos hp hn.1, rfl⟩

/-- Ergodicity identifies the decay exponent with the mean one-step log mass. -/
theorem ReferenceLaw.rate [IsProbabilityMeasure μ] (R : ReferenceLaw μ T L κ)
    (ht : Ergodic T μ) (hinc : L.alg ≤ MeasurableSpace.comap T L.alg) {h : ℝ}
    (hi : Integrable (fun x => Real.log ((κ x).real {y | L.l (T y) = L.l (T x)})) μ)
    (he : (∫ x, Real.log ((κ x).real {y | L.l (T y) = L.l (T x)}) ∂μ) = -h) :
    ∀ᵐ x ∂μ, HasRate (fun n => (κ x).real {y | L.l (T^[n] y) = L.l (T^[n] x)}) (-h) := by
  have hb := ErgodicTheory.tendsto_birkhoffAverage_ae_integral ht hi
  rw [he] at hb
  filter_upwards [hb, R.log_mass ht.toMeasurePreserving hinc] with x hx hl
  change HasRate (fun n => (κ x).real (atom T L.l x n)) (-h)
  refine ⟨Eventually.of_forall fun n => (hl n).1, hx.congr' ?_⟩
  filter_upwards with n
  rw [(hl n).2]
  rfl

end LedrappierYoung
