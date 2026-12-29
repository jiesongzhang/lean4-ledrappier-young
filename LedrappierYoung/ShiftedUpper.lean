import LedrappierYoung.EnvelopeUpper

/-!
# Volume growth above an arbitrary threshold

Multiplication of the forward iterate by `exp (-s * n)` subtracts
`s` from every column exponent. The volume envelope therefore retains
at most the sum of the excesses over `s`, counted with multiplicity.
-/

open MeasureTheory Filter ErgodicTheory
open scoped Topology Matrix.Norms.L2Operator

namespace LedrappierYoung.RegularSplitting

variable {X : Type} [MeasurableSpace X] {μ : Measure X}
    {d k : ℕ} {T : X ≃ᵐ X} {A : X → Matrix (Fin d) (Fin d) ℝ}
    {U : Set X} {lam : Fin k → ℝ} {rank : Finset (Fin k) → ℕ}
    {E : Fin k → X → Submodule ℝ (EuclideanSpace ℝ (Fin d))}

/-- The shifted upper bound holds simultaneously for every real threshold
at each point of the regular set. -/
theorem shifted_upper (R : RegularSplitting μ T A U k lam E rank) {x : X} (hx : x ∈ U)
    (s : ℝ) :
    ∀ c : ℝ, (∑ j : Fin k with s < lam j, (lam j - s) * Module.finrank ℝ (E j x)) < c →
      ∀ᶠ n : ℕ in atTop, Real.log (volumeEnvelope
        (Real.exp (-s * (n : ℝ)) • backwardOrbitCLM A T x (-(n : ℤ)))) / (n : ℝ) < c := by
  let B (i : Fin k) := Module.finBasis ℝ (E i x)
  let b := (R.internal x hx).collectedBasis B
  let F (n : ℕ) := backwardOrbitCLM A T x (-(n : ℤ))
  let G (n : ℕ) := Real.exp (-s * (n : ℝ)) • F n
  have hne (n : ℕ) (j : Σ i : Fin k, Fin (Module.finrank ℝ (E i x))) : F n (b j) ≠ 0 := by
    have hi : Function.Injective (F n) := cocycleZ_injective (R.band ∅).det T x (-(-(n : ℤ)))
    exact fun h => b.ne_zero j (hi (h.trans (map_zero (F n)).symm))
  have hG (n : ℕ) (j : Σ i : Fin k, Fin (Module.finrank ℝ (E i x))) : G n (b j) ≠ 0 :=
    smul_ne_zero (Real.exp_pos (-s * (n : ℝ))).ne' (hne n j)
  have hrate (j : Σ i : Fin k, Fin (Module.finrank ℝ (E i x))) :
      Tendsto (fun n : ℕ => Real.log ‖G n (b j)‖ / (n : ℝ)) atTop (𝓝 (lam j.1 - s)) := by
    have hm : b j ∈ (⨆ i ∈ ({j.1} : Finset (Fin k)), E i x) := by
      rw [← Finset.sup_eq_iSup, Finset.sup_singleton]
      exact (R.internal x hx).collectedBasis_mem B j
    obtain ⟨_, _, i, hi, _, hf⟩ := R.rates x hx {j.1} _ hm (b.ne_zero j)
    rw [Finset.mem_singleton] at hi
    subst i
    apply (hf.sub (tendsto_const_nhds (x := s))).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    change Real.log ‖F n (b j)‖ / (n : ℝ) - s =
      Real.log ‖Real.exp (-s * (n : ℝ)) • F n (b j)‖ / (n : ℝ)
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.log_mul (Real.exp_pos _).ne' (norm_pos_iff.mpr (hne n j)).ne', Real.log_exp,
      add_div, mul_div_cancel_right₀ _ (Nat.cast_pos.mpr hn).ne', sub_eq_add_neg, add_comm]
  have he : (∑ j : Σ i : Fin k, Fin (Module.finrank ℝ (E i x)), max (lam j.1 - s) 0) =
      ∑ i : Fin k with s < lam i, (lam i - s) * Module.finrank ℝ (E i x) := by
    rw [Fintype.sum_sigma, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : s < lam i
    · rw [ite_eq_left hi]
      simp [max_eq_left (sub_nonneg.mpr hi.le), mul_comm]
      exact (sub_mul _ _ _).symm
    · rw [ite_eq_right hi]
      simp [max_eq_right (sub_nonpos.mpr (not_lt.mp hi))]
  exact fun c hc => volumeEnvelope_rate_upper b G (fun j => lam j.1 - s) hG hrate c
    (he.trans_lt hc)

end LedrappierYoung.RegularSplitting
