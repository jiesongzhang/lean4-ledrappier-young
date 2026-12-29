import LedrappierYoung.KernelOverlap
import Information

/-!
# The equality case of the conditional log-cost bound

The ratio of reference and conditional probabilities has mean at most
one. Equality of their mean logarithms forces equality in the tangent
line bound for the logarithm, so the two probabilities agree almost
everywhere. The argument concerns only the observed next atom.
-/

open MeasureTheory ProbabilityTheory Set InvariantGraphs
open scoped ENNReal

namespace LedrappierYoung

variable {X : Type} [mX : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Rigidity of the log bound for two positive weights. Only the
integral of the ratio is bounded, not the pointwise ratio. -/
theorem ae_eq_of_integral_log_eq {p q : X → ℝ≥0∞}
    (hp : ∀ᵐ x ∂μ, 0 < (p x).toReal) (hq : ∀ᵐ x ∂μ, 0 < (q x).toReal)
    (hip : Integrable (fun x => Real.log (p x).toReal) μ)
    (hiq : Integrable (fun x => Real.log (q x).toReal) μ)
    (he : (∫ x, Real.log (q x).toReal ∂μ) = ∫ x, Real.log (p x).toReal ∂μ)
    (hm : Measurable (fun x => q x / p x)) (hb : (∫⁻ x, q x / p x ∂μ) ≤ 1) :
    q =ᵐ[μ] p := by
  let r (x : X) := (q x / p x).toReal
  let f (x : X) := Real.log (q x).toReal - Real.log (p x).toReal + 1
  have hr : Integrable r μ :=
    integrable_toReal_of_lintegral_ne_top hm.aemeasurable
      (ne_top_of_le_ne_top ENNReal.one_ne_top hb)
  have hr₁ : (∫ x, r x ∂μ) ≤ 1 := by
    have hfin : ∀ᵐ x ∂μ, q x / p x < ∞ := by
      filter_upwards [hp, hq] with x hx hy
      exact ENNReal.div_lt_top (ENNReal.toReal_pos_iff.mp hy).2.ne
        (ENNReal.toReal_pos_iff.mp hx).1.ne'
    unfold r
    rw [integral_toReal hm.aemeasurable hfin]
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hb
  have hf : Integrable f μ := (hiq.sub' hip).add (integrable_const (1 : ℝ))
  have hf₁ : (∫ x, f x ∂μ) = 1 := by
    unfold f
    rw [integral_add (hiq.sub' hip) (integrable_const _), integral_sub hiq hip, he,
      sub_self, zero_add, integral_const, probReal_univ, one_smul]
  have hall : ∀ᵐ x ∂μ, 0 < r x ∧ f x = Real.log (r x) + 1 := by
    filter_upwards [hp, hq] with x hx hy
    unfold r f
    rw [ENNReal.toReal_div, Real.log_div hy.ne' hx.ne']
    exact ⟨div_pos hy hx, rfl⟩
  have hle : f ≤ᵐ[μ] r := by
    filter_upwards [hall] with x hx
    rw [hx.2]
    exact le_sub_iff_add_le.mp (Real.log_le_sub_one_of_pos hx.1)
  have heq : f =ᵐ[μ] r := (integral_eq_iff_of_ae_le hf hr hle).mp
    (le_antisymm (integral_mono_ae hf hr hle) (hr₁.trans_eq hf₁.symm))
  filter_upwards [heq, hall, hp, hq] with x hx ht hpx hqx
  have hone : r x = 1 := by
    by_contra h
    have hh := lt_sub_iff_add_lt.mp (Real.log_lt_sub_one_of_pos ht.1 h)
    exact hh.ne (ht.2.symm.trans hx)
  unfold r at hone
  rw [ENNReal.toReal_div, div_eq_one_iff_eq hpx.ne'] at hone
  rw [← ENNReal.ofReal_toReal (ENNReal.toReal_pos_iff.mp hqx).2.ne, hone,
    ENNReal.ofReal_toReal (ENNReal.toReal_pos_iff.mp hpx).2.ne]

/-- If the mean cost of the reference next-atom probabilities equals
the one-step entropy, the reference kernel assigns exactly the true
conditional probability to almost every realised next atom. -/
theorem ae_step_eq_of_cost [StandardBorelSpace X] {L : Label X}
    (κ : @Kernel X X L.alg mX) [IsMarkovKernel κ] {T : X → X} {h : ℝ}
    (ht : Measurable T) (hs : ConcreteEntropy.OneStep L.alg μ T h)
    (hq : ∀ᵐ x ∂μ, 0 < (κ x).real {y | L.l (T y) = L.l (T x)})
    (hi : Integrable (fun x => Real.log ((κ x).real {y | L.l (T y) = L.l (T x)})) μ)
    (he : (∫ x, Real.log ((κ x).real {y | L.l (T y) = L.l (T x)}) ∂μ) = -h) :
    ∀ᵐ x ∂μ, κ x {y | L.l (T y) = L.l (T x)} =
      L.law μ x {y | L.l (T y) = L.l (T x)} := by
  let p (x : X) := L.law μ x {y | L.l (T y) = L.l (T x)}
  let q (x : X) := κ x {y | L.l (T y) = L.l (T x)}
  have hb := L.meas.comp ht
  obtain ⟨hp, hip, hep⟩ := hs.information L.le hb MeasurableSpace.comap_comp.symm
  refine ae_eq_of_integral_log_eq (p := p) (q := q) hp hq hip hi (he.trans hep.symm) ?_ ?_
  · let D := {z : X × X | L.l (T z.2) = L.l (T z.1)}
    have hD : MeasurableSet D :=
      measurableSet_eq_fun (hb.comp measurable_snd) (hb.comp measurable_fst)
    have hmp : Measurable p := Kernel.measurable_kernel_prodMk_left
      (κ := (condExpKernel μ L.alg).comap id (measurable_id'' L.le)) hD
    have hmq : Measurable q := Kernel.measurable_kernel_prodMk_left
      (κ := κ.comap id (measurable_id'' L.le)) hD
    simp only [div_eq_mul_inv]
    exact hmq.mul hmp.inv
  · have hbound := lintegral_fibre_ratio_le (μ := μ) (L := L) κ hb MeasurableSet.univ
    simpa only [q, p, Function.comp_apply, univ_inter, measure_univ, lintegral_const, mul_one] using hbound

end LedrappierYoung
