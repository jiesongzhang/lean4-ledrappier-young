import LedrappierYoung.SpectralGrowth
import LedrappierYoung.SpectralIntervals

/-!
# A single contracting block for forward time

When all exponents are negative, the full ambient space is the one
contracting block. Its model requires no measurable basis change.
-/

open MeasureTheory Set Filter ErgodicTheory
open scoped Topology Matrix.Norms.L2Operator

namespace LedrappierYoung.RegularSplitting

variable {X : Type} [MeasurableSpace X] {μ : Measure X}
    {d k : ℕ} {T : X ≃ᵐ X} {A : X → Matrix (Fin d) (Fin d) ℝ}
    {U : Set X} {lam : Fin k → ℝ} {rank : Finset (Fin k) → ℕ}
    {E : Fin k → X → Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    {K : ℝ}

local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "mat" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)

/-- The block clock used by the Lyapunov norm runs backwards. Using
the inverse system gives contraction in forward time. -/
theorem negative_growth (R : RegularSplitting μ T A U k lam E rank)
    (hK : ∀ x, ‖A x‖ ≤ K ∧ ‖(A x)⁻¹‖ ≤ K) (hn : ∀ i, lam i < 0) :
    ∃ (L : X → V ≃L[ℝ] V) (c σ : ℝ), c + σ < 0 ∧
      (∀ x, (L x).toContinuousLinearMap = mat (A x)) ∧
      Nonempty (BlockGrowth T.symm.toEquiv U L c σ (max 1 K)) := by
  obtain ⟨c, σ, l, hσ, hb, hl, ht⟩ :=
    upper_band Finset.univ (fun j => -lam j) (t := 0) fun j _ => neg_pos.mpr (hn j)
  simp only [neg_neg] at hb
  have G := R.band Finset.univ
  let L (x : X) := ContinuousLinearEquiv.equivOfInverse
    (mat (A x)) (mat (A x)⁻¹) (matrix_left (G.det x)) (matrix_right (G.det x))
  refine ⟨L, c, σ, hl.trans (neg_neg_of_pos ht), fun _ => rfl,
    ⟨fun x j => mat (cocycleZ A T j x), hσ, le_max_left _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x _
    change ‖mat (A x)‖ ≤ _
    rw [Matrix.l2_opNorm_toEuclideanCLM]
    exact (hK x).1.trans (le_max_right _ _)
  · intro x _
    change ‖mat (A x)⁻¹‖ ≤ _
    rw [Matrix.l2_opNorm_toEuclideanCLM]
    exact (hK x).2.trans (le_max_right _ _)
  · intro j v
    exact ((matrix_apply_measurable (measurable_cocycleZ (T := T) G.meas j)).comp
      (measurable_id.prodMk (measurable_const (a := v)))).norm
  · intro x _
    rw [cocycleZ_zero, map_one]
    rfl
  · intro x _ j v
    rw [cocycleZ_add_one G.det, map_mul, mul_apply_eq_comp]
    rfl
  · intro x hx v hv
    have hall : (⨆ i ∈ (Finset.univ : Finset (Fin k)), E i x) = ⊤ := by
      simpa using (R.internal x hx).submodule_iSup_eq_top
    obtain ⟨i, hi, j, hj, hr, hf⟩ := R.rates x hx Finset.univ v (by rw [hall]; trivial) hv
    refine ⟨lam j, -lam i, (hb j hj).1, (hb i hi).2, ?_, ?_⟩
    · simpa only [backwardOrbitCLM, neg_neg] using hf
    · exact hr

end LedrappierYoung.RegularSplitting
