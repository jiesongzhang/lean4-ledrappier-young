import LedrappierYoung.BandCompression
import LedrappierYoung.BandJacobian
import LedrappierYoung.DimensionRigidity
import LedrappierYoung.VolumeEnvelope

/-!
# Lower volume growth above an arbitrary threshold

Compress the rescaled iterate to the band strictly above the threshold.
The rescaling contributes a factor for each dimension of that band,
including the empty band whose determinant is one.
-/

open MeasureTheory Filter ErgodicTheory SmoothDynamics.PesinBlocks
open scoped Topology Matrix.Norms.L2Operator

namespace LedrappierYoung

local notation "V(" n ")" => EuclideanSpace ℝ (Fin n)

variable {X : Type} [MeasurableSpace X] {d m : ℕ} {T : X ≃ᵐ X}
    {A : X → Matrix (Fin d) (Fin d) ℝ} {U : Set X} {x : X}

/-- The scalar acts on the compressed determinant with the dimension
of the band as its exponent. -/
theorem FiberFrame.scaled_det_le_envelope {E : X → Submodule ℝ V(d)}
    (F : FiberFrame E m) (G : InvariantBand T A U E m) (hx : x ∈ U) (j : ℤ) (t : ℝ) :
    |t ^ m * LinearMap.det (F.iter T A x j).toLinearMap| ≤
      volumeEnvelope (t • backwardOrbitCLM A T x j) := by
  have hy : orbit T (-j) x ∈ U := (G.transport hx (E x).zero_mem (-j)).1
  have he := (F.basis x (G.rank x hx)).1
  have hf := (F.basis _ (G.rank _ hy)).1
  let q := coeff (F.e (orbit T (-j) x))
  obtain ⟨B, C, hB, hC, hdet⟩ := volume_compression (t • backwardOrbitCLM A T x j)
    (synth (F.e x)) (coeff (F.e x)) q (norm_synth_le_one he) (norm_coeff_le_one he)
    (norm_coeff_le_one hf) (coeff_synth he)
  have hs : (q.comp ((t • backwardOrbitCLM A T x j).comp (synth (F.e x)))).toLinearMap =
      t • (F.iter T A x j).toLinearMap := by
    apply LinearMap.ext
    intro v
    exact map_smul q t (backwardOrbitCLM A T x j (synth (F.e x) v))
  rw [hs, LinearMap.det_smul, finrank_euclideanSpace_fin] at hdet
  rw [← hdet]
  exact le_volumeEnvelope _ _ _ hB hC

private theorem scaled_log_det {a : ℝ} (ha : a ≠ 0) (s : ℝ) (m : ℕ) {n : ℕ} (hn : 0 < n) :
    Real.log |Real.exp (-s * (n : ℝ)) ^ m * a| / (n : ℝ) =
      Real.log |a| / (n : ℝ) - s * (m : ℝ) := by
  have hp := pow_pos (Real.exp_pos (-s * (n : ℝ))) m
  rw [abs_mul, abs_of_pos hp, Real.log_mul hp.ne' (abs_pos.mpr ha).ne', Real.log_pow,
    Real.log_exp, add_div, ← mul_assoc, mul_div_cancel_right₀ _ (Nat.cast_pos.mpr hn).ne']
  ring

variable {μ : Measure X} {k : ℕ} {lam : Fin k → ℝ} {rank : Finset (Fin k) → ℕ}
    {E : Fin k → X → Submodule ℝ V(d)}

private theorem band_rank_sum (R : RegularSplitting μ T A U k lam E rank)
    (hx : x ∈ U) (I : Finset (Fin k)) :
    rank I = ∑ i ∈ I, Module.finrank ℝ (E i x) := by
  have h := R.dimension_sum hx I
  simp_rw [R.singleton_rank hx] at h
  exact ((R.band I).rank x hx).symm.trans h

/-- The determinant of the band above the threshold gives the lower
bound for the exponential rate of the rescaled volume envelope. -/
theorem RegularSplitting.shifted_lower [IsProbabilityMeasure μ]
    (R : RegularSplitting μ T A U k lam E rank) (ht : Ergodic T μ) {K : ℝ} (hk : 1 ≤ K)
    (hK : ∀ x ∈ U, ‖A x‖ ≤ K ∧ ‖(A x)⁻¹‖ ≤ K) (s : ℝ) :
    ∀ᵐ x ∂μ, ∀ c : ℝ, c < (∑ j : Fin k with s < lam j,
      (lam j - s) * Module.finrank ℝ (E j x)) →
      ∀ᶠ n : ℕ in atTop, c < Real.log (volumeEnvelope
        (Real.exp (-s * (n : ℝ)) • backwardOrbitCLM A T x (-(n : ℤ)))) / (n : ℝ) := by
  let I := Finset.univ.filter (fun i => s < lam i)
  filter_upwards [R.full, R.det_limits I ht (R.integrable_logJac I hk hK)] with x hx hlim
  obtain ⟨_, hn, _, hl⟩ := hlim
  rw [R.integral_logJac I ht hk hK x hx] at hl
  have hshift := hl.sub (tendsto_const_nhds (x := s * (rank I : ℝ)))
  have he : (∑ i ∈ I, lam i * Module.finrank ℝ (E i x)) - s * (rank I : ℝ) =
      ∑ i ∈ I, (lam i - s) * Module.finrank ℝ (E i x) := by
    rw [band_rank_sum R hx I, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => (sub_mul _ _ _).symm
  rw [he] at hshift
  intro c hc
  filter_upwards [hshift.eventually_const_lt hc, eventually_gt_atTop 0] with n h hn'
  have hv := (R.frame I).scaled_det_le_envelope (R.band I) hx (-(n : ℤ))
    (Real.exp (-s * (n : ℝ)))
  have hp := mul_ne_zero (pow_ne_zero (rank I) (Real.exp_pos (-s * (n : ℝ))).ne') (hn n)
  have hb := div_le_div_of_nonneg_right (Real.log_le_log (abs_pos.mpr hp) hv) (Nat.cast_nonneg n)
  rw [scaled_log_det (hn n) s (rank I) hn'] at hb
  exact h.trans_le hb

end LedrappierYoung
