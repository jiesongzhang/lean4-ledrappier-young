import LedrappierYoung.LyapunovGrowthShift
import ErgodicTheory.TwoSided.SplittingAngle
import ErgodicTheory.Lyapunov.Extensions.Corollaries

/-!
# A fixed Euclidean model for a varying subspace

Use the measured orthonormal vectors to define linear maps in both
directions. They have fixed source and target types even away from the
regular set. Only the identities on the regular set require full rank.
-/

open MeasureTheory Set Filter ErgodicTheory
open scoped Topology Matrix.Norms.L2Operator

namespace LedrappierYoung

variable {X : Type} [MeasurableSpace X] {μ : Measure X}
    {m d k : ℕ} {T : X ≃ᵐ X} {A : X → Matrix (Fin d) (Fin d) ℝ}
    {U : Set X} {K c σ : ℝ}

local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "W" => EuclideanSpace ℝ (Fin m)
local notation "op" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)

variable {E : X → Submodule ℝ (EuclideanSpace ℝ (Fin d))}

/-- Decode a coordinate vector by expansion in the moving basis. -/
noncomputable def synth (e : Fin m → V) : W →L[ℝ] V :=
  ∑ i, (EuclideanSpace.proj i).smulRight (e i)

/-- Take inner products against the moving basis. -/
noncomputable def coeff (e : Fin m → V) : V →L[ℝ] W :=
  ∑ i, (innerSL ℝ (e i)).smulRight (EuclideanSpace.basisFun (Fin m) ℝ i)

theorem synth_apply (e : Fin m → V) (v : W) :
    synth e v = ∑ i, v i • e i := by
  simp only [synth, sum_apply, ContinuousLinearMap.smulRight_apply]
  rfl

theorem coeff_apply (e : Fin m → V) (v : V) :
    coeff e v = ∑ i, inner ℝ (e i) v • EuclideanSpace.basisFun (Fin m) ℝ i := by
  simp only [coeff, sum_apply, ContinuousLinearMap.smulRight_apply]
  rfl

theorem coeff_synth {e : Fin m → V} (he : Orthonormal ℝ e) (v : W) :
    coeff e (synth e v) = v := by
  rw [coeff_apply, synth_apply]
  simp only [he.inner_right_fintype]
  simpa only [EuclideanSpace.basisFun_repr] using (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr v

theorem norm_synth {e : Fin m → V} (he : Orthonormal ℝ e) (v : W) :
    ‖synth e v‖ = ‖v‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (synth e v)), ← real_inner_self_eq_norm_sq,
    synth_apply, he.inner_sum, EuclideanSpace.norm_eq]
  simp [sq, Real.norm_eq_abs]

theorem synth_range {e : Fin m → V} :
    LinearMap.range (synth e).toLinearMap = Submodule.span ℝ (Set.range e) := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    change synth e v ∈ _
    rw [synth_apply]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (mem_range_self i))
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    refine ⟨EuclideanSpace.single i 1, ?_⟩
    change synth e _ = _
    simp [synth_apply]

structure FiberFrame (E : X → Submodule ℝ V) (m : ℕ) where
  e : X → Fin m → V
  meas : ∀ i, Measurable fun x => e x i
  basis : ∀ x, Module.finrank ℝ (E x) = m → Orthonormal ℝ (e x) ∧
    Submodule.span ℝ (Set.range (e x)) = E x

namespace FiberFrame

variable (F : FiberFrame E m)

theorem synthesis : Measurable fun p : X × W => synth (F.e p.1) p.2 := by
  simp only [synth_apply]
  exact Finset.measurable_fun_sum _ fun i _ =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i).measurable.comp measurable_snd).smul ((F.meas i).comp measurable_fst)

theorem analysis : Measurable fun p : X × V => coeff (F.e p.1) p.2 := by
  simp only [coeff_apply]
  exact Finset.measurable_fun_sum _ fun i _ =>
    ((continuous_inner (𝕜 := ℝ)).measurable.comp (((F.meas i).comp measurable_fst).prodMk
      measurable_snd)).smul (measurable_const (a := EuclideanSpace.basisFun (Fin m) ℝ i))

theorem range_eq {x} (hx : Module.finrank ℝ (E x) = m) :
    LinearMap.range (synth (F.e x)).toLinearMap = E x :=
  synth_range.trans (F.basis x hx).2

theorem reconstruct {x} (hx : Module.finrank ℝ (E x) = m) {v} (hv : v ∈ E x) :
    synth (F.e x) (coeff (F.e x) v) = v := by
  rw [← F.range_eq hx] at hv
  obtain ⟨w, rfl⟩ := hv
  change synth (F.e x) (coeff (F.e x) (synth (F.e x) w)) = _
  rw [coeff_synth (F.basis x hx).1]
  rfl

theorem mem {x} (hx : Module.finrank ℝ (E x) = m) (v : W) : synth (F.e x) v ∈ E x := by
  rw [← F.range_eq hx]
  exact ⟨v, rfl⟩

end FiberFrame
end LedrappierYoung
