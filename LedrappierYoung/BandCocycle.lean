import LedrappierYoung.InvariantBand
import LedrappierYoung.BlockGrowth

/-!
# The backward cocycle in a fixed Euclidean model

On each invariant band the coordinate change is an isometry. The
backward step at x goes to the frame at the predecessor of x. The
integer orbit maps are computed directly in the ambient cocycle.
-/

open MeasureTheory Set Filter ErgodicTheory
open scoped Topology Matrix.Norms.L2Operator

namespace LedrappierYoung

variable {X : Type} [MeasurableSpace X] {μ : Measure X}
    {m d k : ℕ} {T : X ≃ᵐ X} {A : X → Matrix (Fin d) (Fin d) ℝ}
    {U : Set X} {K c σ : ℝ}

local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "W" => EuclideanSpace ℝ (Fin m)
local notation "mat" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)

variable {E : X → Submodule ℝ (EuclideanSpace ℝ (Fin d))}
open SmoothDynamics.PesinBlocks

namespace FiberFrame

variable (F : FiberFrame E m) (G : InvariantBand T A U E m) {x : X}

noncomputable def back (T : X ≃ᵐ X) (A : X → Matrix (Fin d) (Fin d) ℝ) (x : X) :
    W →L[ℝ] W :=
  (coeff (F.e (T.symm x))).comp ((mat (backwardGen A T x)).comp (synth (F.e x)))

noncomputable def forth (T : X ≃ᵐ X) (A : X → Matrix (Fin d) (Fin d) ℝ) (x : X) :
    W →L[ℝ] W :=
  (coeff (F.e x)).comp ((mat (A (T.symm x))).comp (synth (F.e (T.symm x))))

noncomputable def iter (T : X ≃ᵐ X) (A : X → Matrix (Fin d) (Fin d) ℝ)
    (x : X) (j : ℤ) : W →L[ℝ] W :=
  (coeff (F.e (orbit T (-j) x))).comp ((backwardOrbitCLM A T x j).comp (synth (F.e x)))

include G

theorem back_eq (hx : x ∈ U) (v : W) :
    synth (F.e (T.symm x)) (F.back T A x v) =
      mat (backwardGen A T x) (synth (F.e x) v) :=
  F.reconstruct (G.rank _ (G.past hx)) (G.backward hx (F.mem (G.rank _ hx) v))

theorem forth_eq (hx : x ∈ U) (v : W) :
    synth (F.e x) (F.forth T A x v) =
      mat (A (T.symm x)) (synth (F.e (T.symm x)) v) := by
  have hv := G.forward (G.past hx) (F.mem (G.rank _ (G.past hx)) v)
  rw [T.apply_symm_apply] at hv
  exact F.reconstruct (G.rank _ hx) hv

theorem left (hx : x ∈ U) : Function.LeftInverse (F.forth T A x) (F.back T A x) := by
  intro v
  change coeff (F.e x) (mat (A (T.symm x)) (synth (F.e (T.symm x)) (F.back T A x v))) = v
  rw [F.back_eq G hx, backwardGen, matrix_right (G.det _), coeff_synth (F.basis x (G.rank x hx)).1]

theorem right (hx : x ∈ U) : Function.RightInverse (F.forth T A x) (F.back T A x) := by
  intro v
  change coeff (F.e (T.symm x)) (mat (backwardGen A T x) (synth (F.e x) (F.forth T A x v))) = v
  rw [F.forth_eq G hx, backwardGen, matrix_left (G.det _),
    coeff_synth (F.basis _ (G.rank _ (G.past hx))).1]

/-- Extend the invertible step by the identity off the regular set. -/
noncomputable def step (G : InvariantBand T A U E m) (x : X) : W ≃L[ℝ] W := by
  classical
  exact if hx : x ∈ U then ContinuousLinearEquiv.equivOfInverse
    (F.back T A x) (F.forth T A x) (F.left G hx) (F.right G hx)
    else ContinuousLinearEquiv.refl ℝ W

theorem step_eq (hx : x ∈ U) (v : W) : F.step G x v = F.back T A x v := by
  rw [step, dite_eq_left hx]
  rfl

theorem symm_eq (hx : x ∈ U) (v : W) : (F.step G x).symm v = F.forth T A x v := by
  rw [step, dite_eq_left hx]
  rfl

omit G in
private theorem sandwich_measurable (a b : X → X) (ha : Measurable a) (hb : Measurable b)
    (B : X → Matrix (Fin d) (Fin d) ℝ) (hB : Measurable B) :
    Measurable fun p : X × W =>
      coeff (F.e (b p.1)) (mat (B p.1) (synth (F.e (a p.1)) p.2)) := by
  have hf : Measurable fun p : X × W => (a p.1, p.2) :=
    (ha.comp measurable_fst).prodMk measurable_snd
  have hg := (matrix_apply_measurable hB).comp
    ((measurable_fst : Measurable (Prod.fst : X × W → X)).prodMk (F.synthesis.comp hf))
  have hh := F.analysis.comp ((hb.comp (measurable_fst : Measurable
    (Prod.fst : X × W → X))).prodMk hg)
  exact hh

theorem iter_measurable (j : ℤ) :
    Measurable fun p : X × W => F.iter T A p.1 j p.2 :=
  F.sandwich_measurable id (orbit T (-j)) measurable_id (measurable_orbit T (-j))
    _ (measurable_cocycleZ (T := T) G.meas (-j))

theorem symm_measurable :
    Measurable fun p : X × W => (F.step G p.1).symm p.2 := by
  classical
  have hm : Measurable fun p : X × W => F.forth T A p.1 p.2 :=
    F.sandwich_measurable T.symm id T.symm.measurable measurable_id (fun x => A (T.symm x))
      (G.meas.comp T.symm.measurable)
  suffices (fun p : X × W => (F.step G p.1).symm p.2) =
      fun p : X × W => if p.1 ∈ U then F.forth T A p.1 p.2 else p.2 by
    rw [this]
    exact Measurable.ite (measurable_fst G.set) hm measurable_snd
  funext p
  by_cases h : p.1 ∈ U
  · exact (F.symm_eq G h _).trans (ite_eq_left h).symm
  · rw [step, dite_eq_right h, ite_eq_right h]
    rfl

theorem norm_iter (hx : x ∈ U) (j : ℤ) (v : W) :
    ‖F.iter T A x j v‖ = ‖backwardOrbitCLM A T x j (synth (F.e x) v)‖ := by
  obtain ⟨ho, hv⟩ := G.transport hx (F.mem (G.rank x hx) v) (-j)
  rw [← norm_synth (F.basis _ (G.rank _ ho)).1 (F.iter T A x j v)]
  exact congrArg norm (F.reconstruct (G.rank _ ho) hv)

theorem iter_zero (hx : x ∈ U) : F.iter T A x 0 = ContinuousLinearMap.id ℝ W := by
  ext1 v
  simp only [iter, ContinuousLinearMap.comp_apply, orbit, neg_zero, zpow_zero,
    Equiv.Perm.one_apply, backwardOrbitCLM, cocycleZ_zero, map_one, one_apply_eq_self]
  exact coeff_synth (F.basis _ (G.rank x hx)).1 v

theorem iter_shift (hx : x ∈ U) (j : ℤ) (v : W) :
    F.iter T A (T.symm x) j (F.step G x v) = F.iter T A x (j+1) v := by
  have ho : orbit T (-1) x = T.symm x := by rw [orbit, zpow_neg, zpow_one]; rfl
  simp only [iter, ContinuousLinearMap.comp_apply, F.step_eq G hx, F.back_eq G hx]
  rw [backwardOrbitCLM, backwardOrbitCLM, show -(j+1) = -j-1 by ring,
    cocycleZ_sub_one G.det, map_mul, mul_apply_eq_comp, sub_eq_add_neg, orbit_add, ho]
  rfl

theorem step_bound (hx : x ∈ U) (h : ‖(A (T.symm x))⁻¹‖ ≤ K) (hk : 1 ≤ K) :
    ‖(F.step G x).toContinuousLinearMap‖ ≤ K := by
  refine ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans hk) fun v => ?_
  change ‖F.step G x v‖ ≤ _
  rw [F.step_eq G hx, ← norm_synth (F.basis _ (G.rank _ (G.past hx))).1,
    F.back_eq G hx, backwardGen]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [Matrix.l2_opNorm_toEuclideanCLM, norm_synth (F.basis _ (G.rank x hx)).1]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

theorem symm_bound (hx : x ∈ U) (h : ‖A (T.symm x)‖ ≤ K) (hk : 1 ≤ K) :
    ‖(F.step G x).symm.toContinuousLinearMap‖ ≤ K := by
  refine ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans hk) fun v => ?_
  change ‖(F.step G x).symm v‖ ≤ _
  rw [F.symm_eq G hx, ← norm_synth (F.basis _ (G.rank _ hx)).1, F.forth_eq G hx]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [Matrix.l2_opNorm_toEuclideanCLM, norm_synth (F.basis _ (G.rank _ (G.past hx))).1]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

end FiberFrame
end LedrappierYoung
