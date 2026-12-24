import LedrappierYoung.LyapunovGrowthMET
import LedrappierYoung.LyapunovNorm

/-!
# Backward Lyapunov estimates from the multiplicative ergodic theorem

The weighted norm for a forward exponent `c` has backward rates in the
interval `[-c - δ, -c + δ]`. The same regular points work for every δ.
-/

open MeasureTheory ErgodicTheory
open scoped Matrix.Norms.L2Operator

namespace LedrappierYoung

variable {X : Type} [MeasurableSpace X] {d : ℕ} {T : X ≃ᵐ X}

local notation "V" => EuclideanSpace ℝ (Fin d)

/-- The integer orbit in the backward time convention of the charts. -/
noncomputable def backwardOrbitCLM (A : X → Matrix (Fin d) (Fin d) ℝ)
    (T : X ≃ᵐ X) (x : X) (k : ℤ) : V →L[ℝ] V :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (cocycleZ A T (-k) x)

/-- On every Oseledets block the canonical norm is realized by a linear
frame, dominates the ambient norm, and satisfies both one-step estimates. -/
theorem oseledets_backward_norm {μ : Measure X} [IsProbabilityMeasure μ]
    (hT : Ergodic T μ) (A : X → Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ y, (A y).det ≠ 0) (hmeas : Measurable A)
    (hint : IntegrableLogNorm A μ) (hint' : IntegrableLogNorm (fun y => (A y)⁻¹) μ) :
    ∃ (m : ℕ) (lam : Fin m → ℝ) (E : Fin m → X → Submodule ℝ V),
      StrictAnti lam ∧ (∀ i, MeasurableSubspace (E i)) ∧
      ∀ᵐ x ∂μ, DirectSum.IsInternal (fun i => E i x) ∧
        (∀ i, E i x ≠ ⊥) ∧
        ∀ i, let B := Matrix.toEuclideanCLM (𝕜 := ℝ) (backwardGen A T x)
             Submodule.map B.toLinearMap (E i x) = E i (T.symm x) ∧
             ∀ δ > 0, let N := fun y => lyapNorm (-lam i) δ (backwardOrbitCLM A T y)
                      (∃ F : E i x ≃L[ℝ] E i x, ∀ v : E i x, ‖F v‖ = N x v) ∧
                      ∀ v ∈ E i x, ‖v‖ ≤ N x v ∧
                        Real.exp (-lam i - δ) * N x v ≤ N (T.symm x) (B v) ∧
                        N (T.symm x) (B v) ≤ Real.exp (-lam i + δ) * N x v := by
  obtain ⟨m, lam, E, hanti, hm, hreg⟩ := oseledets_summable_lyap hT A hA hmeas hint hint'
  refine ⟨m, lam, E, hanti, hm, ?_⟩
  have hi := hT.toMeasurePreserving.symm T
  filter_upwards [hreg, hi.quasiMeasurePreserving.ae hreg] with x hx hy
  refine ⟨hx.1, hx.2.1, fun i => ?_⟩
  let B := Matrix.toEuclideanCLM (𝕜 := ℝ) (backwardGen A T x)
  have hb : Submodule.map B.toLinearMap (E i x) = E i (T.symm x) := by
    apply map_of_map_inv (backwardGen_det_ne_zero hA T x)
    have he := hy.2.2.1 i
    rw [T.apply_symm_apply] at he
    rw [backwardGen, Matrix.nonsing_inv_nonsing_inv _ (Ne.isUnit (hA _))]
    exact he
  refine ⟨hb, fun δ hδ => ?_⟩
  obtain ⟨hs, F, hF⟩ := hx.2.2.2 i δ hδ
  constructor
  · refine ⟨F, fun v => ?_⟩
    exact (Real.sqrt_sq (norm_nonneg (F v))).symm.trans (congrArg Real.sqrt (hF v).2)
  intro v hv
  have hw : B v ∈ E i (T.symm x) := by
    rw [← hb]
    exact Submodule.mem_map_of_mem hv
  have h₀ : backwardOrbitCLM A T x 0 = ContinuousLinearMap.id ℝ V := by
    simp only [backwardOrbitCLM, neg_zero, cocycleZ_zero, map_one, ContinuousLinearMap.one_def]
  refine ⟨le_lyapNorm h₀ (hs v hv).2, lyapNorm_shift (P := backwardOrbitCLM A T x)
    (Q := backwardOrbitCLM A T (T.symm x)) hδ (hs v hv).2
    ((hy.2.2.2 i δ hδ).1 _ hw).2 ?_⟩
  intro k
  change backwardOrbitCLM A T (T.symm x) k (B v) = _
  rw [backwardOrbitCLM, backwardOrbitCLM, show -(k + 1) = -k - 1 by ring,
    cocycleZ_sub_one hA, map_mul, mul_apply_eq_comp]
  rfl

end LedrappierYoung
