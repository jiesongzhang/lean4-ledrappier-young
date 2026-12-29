import LedrappierYoung.VolumeCompression
import LedrappierYoung.BandDeterminant

/-!
# Ambient determinants for invariant bands

Synthesis in the initial frame and analysis in the transported frame
are contractions. Thus a band determinant is realized by a bounded
affine expression in the full orbit operator for either sign of time.
-/

open MeasureTheory ErgodicTheory SmoothDynamics.PesinBlocks

namespace LedrappierYoung

local notation "V(" n ")" => EuclideanSpace ℝ (Fin n)

variable {d m : ℕ}

theorem norm_synth_le_one {e : Fin m → V(d)} (he : Orthonormal ℝ e) : ‖synth e‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  exact ((norm_synth he v).trans (one_mul ‖v‖).symm).le

/-- Bessel's inequality bounds the coefficients even for vectors outside the band. -/
theorem norm_coeff_le_one {e : Fin m → V(d)} (he : Orthonormal ℝ e) : ‖coeff e‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  have h (i : Fin m) : coeff e v i = inner ℝ (e i) v := by
    rw [coeff_apply]
    simpa only [EuclideanSpace.basisFun_inner] using
      (EuclideanSpace.basisFun (Fin m) ℝ).orthonormal.inner_right_fintype
        (fun j => inner ℝ (e j) v) i
  rw [one_mul, EuclideanSpace.norm_eq (coeff e v)]
  simp_rw [h]
  exact (Real.sqrt_le_sqrt (he.sum_inner_products_le (s := Finset.univ) v)).trans_eq
    (Real.sqrt_sq (norm_nonneg v))

variable {X : Type} [MeasurableSpace X] {T : X ≃ᵐ X}
    {A : X → Matrix (Fin d) (Fin d) ℝ} {U : Set X} {x : X}

/-- Transport the analysis frame to the endpoint of the orbit segment. -/
theorem FiberFrame.iter_compression {E : X → Submodule ℝ V(d)}
    (F : FiberFrame E m) (G : InvariantBand T A U E m) (hx : x ∈ U) (j : ℤ) :
    ∃ B C : V(d) →L[ℝ] V(d), ‖B‖ ≤ 2 ∧ ‖C‖ ≤ 2 ∧
      LinearMap.det (B.comp (backwardOrbitCLM A T x j) + C).toLinearMap =
        LinearMap.det (F.iter T A x j).toLinearMap := by
  have hy : orbit T (-j) x ∈ U := (G.transport hx (E x).zero_mem (-j)).1
  have he := (F.basis x (G.rank x hx)).1
  have hf := (F.basis _ (G.rank _ hy)).1
  exact volume_compression (backwardOrbitCLM A T x j) (synth (F.e x)) (coeff (F.e x))
    (coeff (F.e (orbit T (-j) x))) (norm_synth_le_one he) (norm_coeff_le_one he)
    (norm_coeff_le_one hf) (coeff_synth he)

variable {μ : Measure X} {k : ℕ} {lam : Fin k → ℝ} {rank : Finset (Fin k) → ℕ}
    {E : Fin k → X → Submodule ℝ V(d)}

/-- A forward band determinant is one of the ambient determinants with
both coefficient norms bounded by two. -/
theorem RegularSplitting.band_compression (R : RegularSplitting μ T A U k lam E rank)
    (I : Finset (Fin k)) (hx : x ∈ U) (n : ℕ) :
    ∃ B C : V(d) →L[ℝ] V(d), ‖B‖ ≤ 2 ∧ ‖C‖ ≤ 2 ∧
      LinearMap.det (B.comp (backwardOrbitCLM A T x (-(n : ℤ))) + C).toLinearMap =
        LinearMap.det ((R.frame I).iter T A x (-(n : ℤ))).toLinearMap :=
  (R.frame I).iter_compression (R.band I) hx (-(n : ℤ))

end LedrappierYoung
