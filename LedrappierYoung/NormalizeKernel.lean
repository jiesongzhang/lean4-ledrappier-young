import InvariantGraphs.Partitions
import SmoothDynamics.ConditionalTower

/-!
# Normalizing proportional measures along a partition

If almost every conditional sample gives a positive finite multiple
of the same weight, normalization admits a version measurable in the
label alone. No choice of a representative of each fibre is needed.
-/

open MeasureTheory ProbabilityTheory Set InvariantGraphs
open SmoothDynamics.ConditionalTower
open scoped ENNReal

namespace LedrappierYoung

/-- A weight kernel that is proportional along almost every fibre gives
a label-measurable probability kernel after normalization. -/
theorem normalize_kernel {X : Type} [mX : MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {L : Label X} (M : Kernel X X)
    (hmass : ∀ᵐ x ∂μ, M x univ ≠ 0 ∧ M x univ ≠ ∞)
    (hprop : ∀ᵐ x ∂μ, ∀ᵐ y ∂L.law μ x,
      ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ M x = c • M y) :
    ∃ κ : @Kernel X X L.alg mX, IsMarkovKernel κ ∧
      ∀ᵐ x ∂μ, κ x = (M x univ)⁻¹ • M x := by
  classical
  let U := {x : X | M x univ ≠ 0 ∧ M x univ ≠ ∞}
  have hm := M.measurable_coe MeasurableSet.univ
  have hU : MeasurableSet U := by
    have h₀ : MeasurableSet {x | M x univ = 0} := measurableSet_eq_fun hm measurable_const
    have htop : MeasurableSet {x | M x univ = ∞} := measurableSet_eq_fun hm measurable_const
    exact h₀.compl.inter htop.compl
  let f (x : X) := (M x univ)⁻¹ • M x
  have hf : Measurable f := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [f, Measure.smul_apply, smul_eq_mul]
    exact hm.inv.mul (M.measurable_coe hs)
  let K : Kernel X X :=
    ⟨U.piecewise f (fun _ => μ), Measurable.piecewise hU hf measurable_const⟩
  have hK (x : X) : K x = U.piecewise f (fun _ => μ) x := rfl
  letI : IsMarkovKernel K := by
    refine ⟨fun x => ?_⟩
    rw [hK]
    by_cases hx : x ∈ U
    · rw [piecewise_eq_of_mem _ _ _ hx]
      refine ⟨?_⟩
      rw [f, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hx.1 hx.2]
    · rw [piecewise_eq_of_notMem _ _ _ hx]
      infer_instance
  refine ⟨K ∘ₖ condExpKernel μ L.alg, inferInstance, ?_⟩
  filter_upwards [ae_ae_condExpKernel L.le hmass, hprop] with x hfull hx
  have heq : ⇑K =ᵐ[condExpKernel μ L.alg x] fun _ => f x := by
    filter_upwards [hfull, hx] with y hy hy'
    obtain ⟨c, hc, hc', he⟩ := hy'
    rw [hK, piecewise_eq_of_mem _ _ _ (show y ∈ U from hy)]
    unfold f
    rw [he, Measure.smul_apply, smul_eq_mul, smul_smul,
      ENNReal.mul_inv (.inl hc) (.inl hc'), mul_comm c⁻¹, ENNReal.inv_mul_cancel_right hc hc']
  rw [Kernel.comp_apply, Measure.bind_congr_right heq, Measure.bind_const, measure_univ, one_smul]

end LedrappierYoung
