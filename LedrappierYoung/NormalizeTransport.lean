import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Normalization of a scalar change of variables

The Jacobian of a weighted family is constant on the restricted fibre.
Dividing by the two total masses turns its transport identity into a
conditional probability and gives the exact logarithmic correction.
-/

open MeasureTheory Set
open scoped ENNReal

namespace LedrappierYoung

theorem normalize_transport {X : Type} [MeasurableSpace X] {T : X → X} {E : Set X}
    {M N α β : Measure X} {J : ℝ}
    (hM : M univ ≠ 0 ∧ M univ ≠ ∞) (hN : N univ ≠ 0 ∧ N univ ≠ ∞)
    (ha : α = (M univ)⁻¹ • M) (hb : β = (N univ)⁻¹ • N)
    (h : ∀ s : Set X, MeasurableSet s →
      N s = ENNReal.ofReal (Real.exp J) * M (T ⁻¹' s ∩ E)) :
    0 < α.real E ∧ Real.log (α.real E) =
      -J + Real.log (N.real univ) - Real.log (M.real univ) ∧
    ∀ s : Set X, MeasurableSet s → α (T ⁻¹' s ∩ E) = β s * α E := by
  have hu := h univ MeasurableSet.univ
  rw [preimage_univ, univ_inter] at hu
  have hu' : N.real univ = Real.exp J * M.real E := by
    rw [measureReal_def, hu, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
    rfl
  have hp : 0 < M.real E := by
    have ht : 0 < N.real univ := ENNReal.toReal_pos hN.1 hN.2
    rw [hu'] at ht
    exact pos_of_mul_pos_right ht (Real.exp_pos _).le
  have hm : 0 < M.real univ := ENNReal.toReal_pos hM.1 hM.2
  have he : α.real E = (M.real univ)⁻¹ * M.real E := by
    rw [ha, measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv]
    rfl
  refine ⟨he.symm ▸ mul_pos (inv_pos.mpr hm) hp, ?_, ?_⟩
  · rw [he, hu', Real.log_mul (inv_pos.mpr hm).ne' hp.ne', Real.log_inv,
      Real.log_mul (Real.exp_pos _).ne' hp.ne', Real.log_exp]
    ring
  · intro s hs
    rw [ha, hb, smul_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      h s hs]
    symm
    calc
      _ = ((N univ)⁻¹ * (ENNReal.ofReal (Real.exp J) * M E)) *
          ((M univ)⁻¹ * M (T ⁻¹' s ∩ E)) := by ac_rfl
      _ = _ := by rw [← hu, ENNReal.inv_mul_cancel hN.1 hN.2, one_mul]

end LedrappierYoung
