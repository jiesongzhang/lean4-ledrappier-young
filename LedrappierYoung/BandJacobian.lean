import LedrappierYoung.BandBasis
import LedrappierYoung.DeterminantRate
import LedrappierYoung.BandDeterminant
import LedrappierYoung.IntegrableJacobian

/-!
# The integral of the log Jacobian on a band

At a common regular point the determinant bound applied to an adapted
basis gives an upper bound in each direction of time. The two determinant
rates are opposite, so the bounds give equality. The dimensions of the
individual exponent spaces are constant throughout the regular set.
-/

open MeasureTheory Filter
open scoped Topology Matrix.Norms.L2Operator

namespace LedrappierYoung.RegularSplitting

variable {X : Type} [MeasurableSpace X] {μ : Measure X}
    {d k : ℕ} {T : X ≃ᵐ X} {A : X → Matrix (Fin d) (Fin d) ℝ}
    {U : Set X} {lam : Fin k → ℝ} {rank : Finset (Fin k) → ℕ}
    {E : Fin k → X → Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    (R : RegularSplitting μ T A U k lam E rank) (I : Finset (Fin k))
    [IsProbabilityMeasure μ]

/-- The mean log Jacobian equals the sum of the exponents in the band,
each counted with its multiplicity at any regular point. -/
theorem integral_logJac_of_integrable (ht : Ergodic T μ) (hi : Integrable (R.logJac I) μ)
    (x : X) (hx : x ∈ U) :
    (∫ z, R.logJac I z ∂μ) = ∑ i ∈ I, lam i * Module.finrank ℝ (E i x) := by
  obtain ⟨y, hy, hbn, hfn, hbl, hfl⟩ := (R.full.and (R.det_limits I ht hi)).exists
  obtain ⟨b, hb⟩ := R.exists_bandBasis I hy
  have hrate (j : Σ i : I, Fin (Module.finrank ℝ (E i.val y))) :
      Tendsto (fun n : ℕ => Real.log ‖(R.frame I).iter T A y (n : ℤ) (b j)‖ / (n : ℝ))
        atTop (𝓝 (-lam j.1.val)) ∧
      Tendsto (fun n : ℕ => Real.log ‖(R.frame I).iter T A y (-(n : ℤ)) (b j)‖ / (n : ℝ))
        atTop (𝓝 (lam j.1.val)) := by
    have hm : R.embed I y (b j) ∈ (⨆ i ∈ ({j.1.val} : Finset (Fin k)), E i y) := by
      rw [← Finset.sup_eq_iSup, Finset.sup_singleton]
      exact hb j
    have hn : R.embed I y (b j) ≠ 0 := by
      rw [embed, ← norm_pos_iff, norm_synth ((R.frame I).basis y ((R.band I).rank y hy)).1]
      exact norm_pos_iff.mpr (b.ne_zero j)
    obtain ⟨p, hp, q, hq, hback, hfwd⟩ := R.rates y hy {j.1.val} _ hm hn
    rw [Finset.mem_singleton] at hp hq
    subst p
    subst q
    simp_rw [(R.frame I).norm_iter (R.band I) hy]
    exact ⟨hback, hfwd⟩
  have hf := determinant_rate b (fun n => (R.frame I).iter T A y (-(n : ℤ)))
    (fun j => lam j.1.val) _ hfn (fun j => (hrate j).2) hfl
  have hb' := determinant_rate b (fun n => (R.frame I).iter T A y (n : ℤ))
    (fun j => -lam j.1.val) _ hbn (fun j => (hrate j).1) hbl
  rw [Finset.sum_neg_distrib] at hb'
  refine (le_antisymm hf (neg_le_neg_iff.mp hb')).trans
    ((sum_bandIndex I (fun i => Module.finrank ℝ (E i y)) lam).trans ?_)
  refine Finset.sum_congr rfl fun i _ => ?_
  have hr (z : X) (hz : z ∈ U) : Module.finrank ℝ (E i z) = rank {i} := by
    have h := (R.band {i}).rank z hz
    change Module.finrank ℝ ↥(⨆ j ∈ ({i} : Finset (Fin k)), E j z) = _ at h
    rw [← Finset.sup_eq_iSup, Finset.sup_singleton] at h
    exact h
  rw [hr y hy, hr x hx]

/-- Uniform bounds on the cocycle and its inverse ensure integrability. -/
theorem integral_logJac (ht : Ergodic T μ) {K : ℝ} (hk : 1 ≤ K)
    (hK : ∀ x ∈ U, ‖A x‖ ≤ K ∧ ‖(A x)⁻¹‖ ≤ K) (x : X) (hx : x ∈ U) :
    (∫ z, R.logJac I z ∂μ) = ∑ i ∈ I, lam i * Module.finrank ℝ (E i x) :=
  R.integral_logJac_of_integrable I ht (R.integrable_logJac I hk hK) x hx

end LedrappierYoung.RegularSplitting
