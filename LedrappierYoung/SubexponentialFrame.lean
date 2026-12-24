import LedrappierYoung.ContractingFrame
import LedrappierYoung.SpectralGrowth
import LedrappierYoung.SpectralIntervals

/-!
# A finite-time growth estimate in adapted coordinates

Use a positive upper bound for the forward rates even when zero occurs.
Unlike a contracting frame, this frame is allowed to expand slowly.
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

/-- With the clock reversed, the forward cocycle is one block whose
upper rate can be chosen below any strict upper bound of the spectrum. -/
theorem growth_below (R : RegularSplitting μ T A U k lam E rank)
    (hK : ∀ x, ‖A x‖ ≤ K ∧ ‖(A x)⁻¹‖ ≤ K) {η : ℝ} (hn : ∀ i, lam i < η) :
    ∃ (L : X → V ≃L[ℝ] V) (c σ : ℝ), c + σ < η ∧
      (∀ x, (L x).toContinuousLinearMap = mat (A x)) ∧
      Nonempty (BlockGrowth T.symm.toEquiv U L c σ (max 1 K)) := by
  obtain ⟨c, σ, l, hσ, hb, hl, ht⟩ :=
    upper_band Finset.univ (fun j => -lam j) (t := -η) fun j _ => neg_lt_neg (hn j)
  simp only [neg_neg] at hb
  have G := R.band Finset.univ
  let L (x : X) := ContinuousLinearEquiv.equivOfInverse
    (mat (A x)) (mat (A x)⁻¹) (matrix_left (G.det x)) (matrix_right (G.det x))
  refine ⟨L, c, σ, by linarith only [hl, ht], fun _ => rfl,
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

open MeasureTheory Metric Set

namespace LedrappierYoung

variable {X V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : X → V → V} {L P : X → V ≃L[ℝ] V} {M α c σ K δ η ε : ℝ}
    {U Y : Set X} {T : X ≃ X}

variable [MeasurableSpace X] {μ : Measure X} {ρ : X → ℝ}

theorem BlockFrame.expand (H : BlockFrame T U L P c δ)
    (F : AmbientDerivative univ f (fun x => (L x).toContinuousLinearMap) M α)
    (hzero : ∀ x, f x 0 = 0) (S : RegularScale μ T Y (fun x => frameCost (P x)) ρ M α ε η)
    (hY : Y ⊆ U) (hη : 0 < η) (he : 0 < ε) (hs : ε + Real.exp (c+δ) ≤ Real.exp η)
    {x : X} (hx : x ∈ Y) (v : V) (hv : ‖P x v‖ ≤ ρ x) :
    ‖P (T.symm x) (f x v)‖ ≤ Real.exp η * ‖P x v‖ := by
  have hv' := H.dominates (hY hx) v
  have herr := F.radial_error hzero (S.pos x) (S.small x) x v (hv'.trans hv)
  have hmul : frameCost (P (T.symm x)) * (M * ρ x ^ α) ≤ ε := by
    rw [← mul_assoc]
    refine le_trans ?_ (S.error x hx)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (frameCost_pos _).le (Real.one_le_exp hη.le))
      (zero_le_one.trans F.size)) (Real.rpow_nonneg (S.pos x).le _)
  have he' : ‖P (T.symm x) (f x v) - P (T.symm x) (L x v)‖ ≤ ε * ‖P x v‖ := by
    rw [← map_sub]
    refine ((P (T.symm x)).toContinuousLinearMap.le_of_opNorm_le
      (norm_le_frameCost _) _).trans ?_
    refine (mul_le_mul_of_nonneg_left herr (frameCost_pos _).le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul hmul hv' (norm_nonneg _) he.le
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add he' (H.step x (hY hx) v).2).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right hs (norm_nonneg _)

end LedrappierYoung
