import LedrappierYoung.VolumeEnvelope
import LedrappierYoung.BandJacobian

/-!
# Upper volume growth at a regular point

Collect bases of the exponent spaces in the ambient space. The
positive part of the growth rate of each column then contributes
exactly one copy of its positive exponent to the envelope bound.
-/

open MeasureTheory Filter ErgodicTheory
open scoped Topology Matrix.Norms.L2Operator

namespace LedrappierYoung.RegularSplitting

variable {X : Type} [MeasurableSpace X] {μ : Measure X}
    {d k : ℕ} {T : X ≃ᵐ X} {A : X → Matrix (Fin d) (Fin d) ℝ}
    {U : Set X} {lam : Fin k → ℝ} {rank : Finset (Fin k) → ℕ}
    {E : Fin k → X → Submodule ℝ (EuclideanSpace ℝ (Fin d))}

/-- At every regular point, the upper exponential rate of the forward
volume envelope is bounded by the sum of positive exponents with multiplicity. -/
theorem envelope_upper (R : RegularSplitting μ T A U k lam E rank) {x : X} (hx : x ∈ U) :
    ∀ c : ℝ, (∑ j : Fin k with 0 < lam j, lam j * Module.finrank ℝ (E j x)) < c →
      ∀ᶠ n : ℕ in atTop,
        Real.log (volumeEnvelope (backwardOrbitCLM A T x (-(n : ℤ)))) / (n : ℝ) < c := by
  let B (i : Fin k) := Module.finBasis ℝ (E i x)
  let b := (R.internal x hx).collectedBasis B
  let F (n : ℕ) := backwardOrbitCLM A T x (-(n : ℤ))
  have hne (n : ℕ) (j : Σ i : Fin k, Fin (Module.finrank ℝ (E i x))) : F n (b j) ≠ 0 := by
    have hi : Function.Injective (F n) := cocycleZ_injective (R.band ∅).det T x (-(-(n : ℤ)))
    exact fun h => b.ne_zero j (hi (h.trans (map_zero (F n)).symm))
  have hrate (j : Σ i : Fin k, Fin (Module.finrank ℝ (E i x))) :
      Tendsto (fun n : ℕ => Real.log ‖F n (b j)‖ / (n : ℝ)) atTop (𝓝 (lam j.1)) := by
    have hm : b j ∈ (⨆ i ∈ ({j.1} : Finset (Fin k)), E i x) := by
      rw [← Finset.sup_eq_iSup, Finset.sup_singleton]
      exact (R.internal x hx).collectedBasis_mem B j
    obtain ⟨_, _, i, hi, _, hf⟩ := R.rates x hx {j.1} _ hm (b.ne_zero j)
    rw [Finset.mem_singleton] at hi
    subst i
    exact hf
  have he : (∑ j : Σ i : Fin k, Fin (Module.finrank ℝ (E i x)), max (lam j.1) 0) =
      ∑ i : Fin k with 0 < lam i, lam i * Module.finrank ℝ (E i x) := by
    rw [Fintype.sum_sigma, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : 0 < lam i
    · rw [ite_eq_left hi]
      simp [max_eq_left hi.le, mul_comm]
    · rw [ite_eq_right hi]
      simp [max_eq_right (not_lt.mp hi)]
  exact fun c hc => volumeEnvelope_rate_upper b F (fun j => lam j.1) hne hrate c (he.trans_lt hc)

end LedrappierYoung.RegularSplitting
