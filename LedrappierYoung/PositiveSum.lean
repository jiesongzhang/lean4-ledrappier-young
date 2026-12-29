import LedrappierYoung.EnvelopeUpper
import LedrappierYoung.EnvelopeStatistic
import LedrappierYoung.BandCompression
import LedrappierYoung.BandJacobian

/-!
# A measurable realization of the sum of positive Lyapunov exponents

The upper bound uses a basis of the entire splitting. For the reverse
bound the determinant of the expanding band is one admissible test of
the envelope. The same statistic works across ergodic components of
different dimensions and spectra.
-/

open MeasureTheory Filter ErgodicTheory SmoothDynamics.PesinBlocks
open scoped Topology Matrix.Norms.L2Operator ENNReal

namespace LedrappierYoung.RegularSplitting

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {d k : ℕ} {T : X ≃ᵐ X} {A : X → Matrix (Fin d) (Fin d) ℝ}
    {U : Set X} {lam : Fin k → ℝ} {rank : Finset (Fin k) → ℕ}
    {E : Fin k → X → Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    (R : RegularSplitting μ T A U k lam E rank)

include R

theorem volume_limit (ht : Ergodic T μ) {K : ℝ} (hk : 1 ≤ K)
    (hK : ∀ x ∈ U, ‖A x‖ ≤ K ∧ ‖(A x)⁻¹‖ ≤ K) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ =>
      Real.log (volumeEnvelope (backwardOrbitCLM A T x (-(n : ℤ)))) / (n : ℝ)) atTop
      (𝓝 (∑ j : Fin k with 0 < lam j, lam j * Module.finrank ℝ (E j x))) := by
  let I := Finset.univ.filter (fun i => 0 < lam i)
  filter_upwards [R.full, R.det_limits I ht (R.integrable_logJac I hk hK)] with x hx hlim
  obtain ⟨_, hn, _, hl⟩ := hlim
  rw [R.integral_logJac _ ht hk hK x hx] at hl
  refine tendsto_order.mpr ⟨?_, R.envelope_upper hx⟩
  intro c hc
  filter_upwards [hl.eventually_const_lt hc] with n h
  obtain ⟨B, C, hB, hC, he⟩ := R.band_compression I hx n
  refine h.trans_le (div_le_div_of_nonneg_right (Real.log_le_log (abs_pos.mpr (hn n)) ?_)
    (Nat.cast_nonneg _))
  rw [← he]
  exact le_volumeEnvelope _ _ _ hB hC

theorem volume_statistic (ht : Ergodic T μ) {K : ℝ} (hk : 1 ≤ K)
    (hK : ∀ x ∈ U, ‖A x‖ ≤ K ∧ ‖(A x)⁻¹‖ ≤ K) (x : X) (hx : x ∈ U) :
    ∀ᵐ y ∂μ, volumeStatistic A T y =
      ∑ j : Fin k with 0 < lam j, lam j * Module.finrank ℝ (E j x) := by
  filter_upwards [R.full, R.volume_limit ht hk hK] with y hy h
  refine (volumeStatistic_eq_of_tendsto h).trans ?_
  exact (R.integral_logJac _ ht hk hK y hy).symm.trans (R.integral_logJac _ ht hk hK x hx)

end LedrappierYoung.RegularSplitting
