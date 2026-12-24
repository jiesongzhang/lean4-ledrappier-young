import LedrappierYoung.LyapunovGrowthFrame
import ErgodicTheory.TwoSided.Splitting
import ErgodicTheory.TwoSided.CocycleZ

/-!
# Weighted orbits on Oseledets subspaces

We use the two-sided integer cocycle to keep the forward and backward
sums on the same regular set. Reversing time negates the exponent.
-/

open MeasureTheory Filter ErgodicTheory
open scoped Topology Matrix.Norms.L2Operator

namespace LedrappierYoung

variable {X : Type} [MeasurableSpace X] {d : ℕ} {T : X ≃ᵐ X}
    {A : X → Matrix (Fin d) (Fin d) ℝ} {x : X}

local notation "V" => EuclideanSpace ℝ (Fin d)

/-- Interpret the pair of limits in the splitting theorem on the full
integer orbit, allowing both choices of time orientation. -/
theorem summable_lyap_cocycleZ {c δ : ℝ} (hδ : 0 < δ) {v : V}
    (hg : v ≠ 0 →
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
        Real.log ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (cocycle A T n x) v‖) atTop (𝓝 c) ∧
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
        Real.log ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
          (cocycle A T n ((⇑T.symm)^[n] x))⁻¹ v‖) atTop (𝓝 (-c))) :
    Summable (fun k : ℤ => ‖lyapWeight c δ k •
      Matrix.toEuclideanCLM (𝕜 := ℝ) (cocycleZ A T k x) v‖ ^ 2) ∧
    Summable (fun k : ℤ => ‖lyapWeight (-c) δ k •
      Matrix.toEuclideanCLM (𝕜 := ℝ) (cocycleZ A T (-k) x) v‖ ^ 2) := by
  let P := fun k : ℤ => Matrix.toEuclideanCLM (𝕜 := ℝ) (cocycleZ A T k x)
  suffices h : Summable (fun k : ℤ => ‖lyapWeight c δ k • P k v‖ ^ 2) from
    ⟨h, summable_lyap_reverse (P := P) h⟩
  by_cases hv : v = 0
  · simp [hv]
  obtain ⟨hf, hb⟩ := hg hv
  refine summable_lyap hδ P v ?_ ?_
  · simp only [P, cocycleZ_natCast, div_eq_inv_mul]
    exact hf
  · simp only [P, cocycleZ_neg, cocycle_backwardGen, div_eq_inv_mul]
    exact hb

/-- Every time slice of an invertible matrix cocycle acts injectively. -/
theorem cocycleZ_injective (hA : ∀ y, (A y).det ≠ 0) (T : X ≃ᵐ X) (x : X) (k : ℤ) :
    Function.Injective (Matrix.toEuclideanCLM (𝕜 := ℝ) (cocycleZ A T k x)) := by
  refine Function.LeftInverse.injective
    (g := Matrix.toEuclideanCLM (𝕜 := ℝ) (cocycleZ A T k x)⁻¹) fun v => ?_
  rw [← mul_apply_eq_comp, ← map_mul, Matrix.nonsing_inv_mul _
    (Ne.isUnit (cocycleZ_det_ne_zero hA k x)), map_one, one_apply_eq_self]

/-- The measurable equivariant Oseledets splitting has a single conull
set on which every block, for every positive penalty, admits a Lyapunov
norm. The forward and backward series give the same norm. The realizing
linear maps are chosen pointwise. -/
theorem oseledets_summable_lyap {μ : Measure X} [IsProbabilityMeasure μ]
    (hT : Ergodic T μ) (A : X → Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ y, (A y).det ≠ 0) (hmeas : Measurable A)
    (hint : IntegrableLogNorm A μ) (hint' : IntegrableLogNorm (fun y => (A y)⁻¹) μ) :
    ∃ (m : ℕ) (lam : Fin m → ℝ) (E : Fin m → X → Submodule ℝ V),
      StrictAnti lam ∧ (∀ i, MeasurableSubspace (E i)) ∧
      ∀ᵐ x ∂μ, DirectSum.IsInternal (fun i => E i x) ∧
        (∀ i, E i x ≠ ⊥) ∧
        (∀ i, Submodule.map (Matrix.toEuclideanCLM (𝕜 := ℝ) (A x)).toLinearMap (E i x)
          = E i (T x)) ∧
        ∀ i, ∀ δ > 0,
          (∀ v ∈ E i x,
            Summable (fun k : ℤ => ‖lyapWeight (lam i) δ k •
              Matrix.toEuclideanCLM (𝕜 := ℝ) (cocycleZ A T k x) v‖ ^ 2) ∧
            Summable (fun k : ℤ => ‖lyapWeight (-lam i) δ k •
              Matrix.toEuclideanCLM (𝕜 := ℝ) (cocycleZ A T (-k) x) v‖ ^ 2)) ∧
          ∃ F : E i x ≃L[ℝ] E i x, ∀ v : E i x,
            (‖F v‖ ^ 2 = ∑' k : ℤ, ‖lyapWeight (lam i) δ k •
              Matrix.toEuclideanCLM (𝕜 := ℝ) (cocycleZ A T k x) v‖ ^ 2) ∧
            (‖F v‖ ^ 2 = ∑' k : ℤ, ‖lyapWeight (-lam i) δ k •
              Matrix.toEuclideanCLM (𝕜 := ℝ) (cocycleZ A T (-k) x) v‖ ^ 2) := by
  obtain ⟨m, lam, E, hanti, hm, hreg⟩ := oseledets_splitting hT A hA hmeas hint hint'
  refine ⟨m, lam, E, hanti, hm, ?_⟩
  filter_upwards [hreg] with x hx
  obtain ⟨hd, hn, he, hg⟩ := hx
  refine ⟨hd, hn, he, ?_⟩
  intro i δ hδ
  have hs := fun v hv => summable_lyap_cocycleZ hδ (hg i v hv)
  refine ⟨hs, ?_⟩
  let P := fun k : ℤ => Matrix.toEuclideanCLM (𝕜 := ℝ) (cocycleZ A T k x)
  have h₀ : P 0 = ContinuousLinearMap.id ℝ V := by
    simp only [P, cocycleZ_zero, map_one, ContinuousLinearMap.one_def]
  obtain ⟨F, hF⟩ := exists_lyap_block_frame (c := lam i) (δ := δ) (E i x) P h₀
    (cocycleZ_injective hA T x) (fun v hv => (hs v hv).1)
  refine ⟨F, fun v => ⟨hF v, (hF v).trans ?_⟩⟩
  refine ((Equiv.neg ℤ).tsum_eq
    (fun k => ‖lyapWeight (lam i) δ k • P k v‖ ^ 2)).symm.trans ?_
  refine tsum_congr fun k => ?_
  change ‖lyapWeight (lam i) δ (-k) • P (-k) v‖ ^ 2 = _
  rw [lyapWeight, lyapWeight, Int.cast_neg, abs_neg, neg_mul_neg, neg_neg]

end LedrappierYoung
