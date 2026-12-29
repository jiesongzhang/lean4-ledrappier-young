import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Invariant measures with an asymptotic coupling

Two invariant probabilities coincide if a coupling pairs points whose
backward orbits approach one another. The coupling itself need not be
invariant. Only the two marginal distributions enter the integral of
the difference of a test function.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology BoundedContinuousFunction

namespace LedrappierYoung

variable {X : Type} [MetricSpace X] [mX : MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X}

/-- The two marginals of an asymptotic coupling are equal when they
are invariant. No continuity or ergodicity of the dynamics is needed. -/
theorem eq_of_asymptotic_marginals {γ : Measure (X × X)} [IsProbabilityMeasure γ]
    (h₁ : MeasurePreserving Prod.fst γ μ) (h₂ : MeasurePreserving Prod.snd γ ν)
    (ht : MeasurePreserving T μ μ) (hν : MeasurePreserving T ν ν)
    (h : ∀ᵐ p ∂γ, Tendsto (fun n : ℕ => dist (T.symm^[n] p.1) (T.symm^[n] p.2))
      atTop (𝓝 0)) : ν = μ := by
  letI : IsProbabilityMeasure ν := by
    rw [← h₂.map_eq]
    exact (Measure.isProbabilityMeasure_map_iff h₂.aemeasurable).mpr inferInstance
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let A (n : ℕ) (p : X × X) := T.symm^[n] p.1
  let B (n : ℕ) (p : X × X) := T.symm^[n] p.2
  have ha (n : ℕ) : MeasurePreserving (A n) γ μ := ((ht.symm T).iterate n).comp h₁
  have hb (n : ℕ) : MeasurePreserving (B n) γ ν := ((hν.symm T).iterate n).comp h₂
  have hf := f.continuous.measurable
  have hpush {ρ : Measure X} (u : X × X → X) (hu : MeasurePreserving u γ ρ) :
      Integrable (fun p => f (u p)) γ ∧ (∫ p, f (u p) ∂γ) = ∫ x, f x ∂ρ := by
    have he := integral_map hu.aemeasurable hf.aestronglyMeasurable
    rw [hu.map_eq] at he
    exact ⟨Integrable.of_bound (hf.comp hu.measurable).aestronglyMeasurable ‖f‖
      (ae_of_all _ fun p => f.norm_coe_le_norm (u p)), he.symm⟩
  let F (n : ℕ) (p : X × X) := f (B n p) - f (A n p)
  have hint (n : ℕ) : (∫ p, F n p ∂γ) = (∫ x, f x ∂ν) - ∫ x, f x ∂μ := by
    obtain ⟨ha₁, ha₂⟩ := hpush (A n) (ha n)
    obtain ⟨hb₁, hb₂⟩ := hpush (B n) (hb n)
    unfold F
    rw [integral_sub hb₁ ha₁, ha₂, hb₂]
  have hlim : ∀ᵐ p ∂γ, Tendsto (fun n => F n p) atTop (𝓝 0) := by
    filter_upwards [h] with p hp
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous f.continuous) ε hε
    filter_upwards [hp.eventually_lt_const hδ] with n hn
    change dist (f (B n p) - f (A n p)) 0 < ε
    rw [dist_zero_right, ← dist_eq_norm, dist_comm]
    exact hu hn
  have hconv := tendsto_integral_of_dominated_convergence (μ := γ) (F := F)
    (f := fun _ => (0 : ℝ)) (fun _ => ‖f‖ + ‖f‖)
    (fun n => ((hf.comp (hb n).measurable).sub (hf.comp (ha n).measurable)).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun p =>
      (norm_sub_le _ _).trans (add_le_add (f.norm_coe_le_norm (B n p))
        (f.norm_coe_le_norm (A n p)))) hlim
  simp only [hint, integral_zero] at hconv
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hconv)

/-- A kernel defined on a sub-σ-algebra gives such a coupling by
integrating its values against the original probability. -/
theorem eq_of_asymptotic_coupling {A : MeasurableSpace X}
    {κ : @Kernel X X A mX} [IsMarkovKernel κ]
    (hA : A ≤ mX) (ht : MeasurePreserving T μ μ) (hν : MeasurePreserving T ν ν)
    (hmix : ∀ s, MeasurableSet s → ν s = ∫⁻ x, κ x s ∂μ)
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂κ x, Tendsto
      (fun n : ℕ => dist (T.symm^[n] x) (T.symm^[n] y)) atTop (𝓝 0)) :
    ν = μ := by
  let K := κ.comap id (measurable_id'' hA)
  have hK : K ∘ₘ μ = ν := by
    ext s hs
    rw [Measure.bind_apply hs K.aemeasurable]
    exact (hmix s hs).symm
  have h₁ : MeasurePreserving Prod.fst (μ ⊗ₘ K) μ := ⟨measurable_fst, Measure.fst_compProd μ K⟩
  have h₂ : MeasurePreserving Prod.snd (μ ⊗ₘ K) ν :=
    ⟨measurable_snd, (Measure.snd_compProd μ K).trans hK⟩
  apply eq_of_asymptotic_marginals h₁ h₂ ht hν
  let d (n : ℕ) (p : X × X) := dist (T.symm^[n] p.1) (T.symm^[n] p.2)
  have hd (n : ℕ) : Measurable (d n) :=
    ((T.symm.measurable.iterate n).comp measurable_fst).dist
      ((T.symm.measurable.iterate n).comp measurable_snd)
  have hsmall (ε : ℝ) (hε : 0 < ε) :
      ∀ᵐ p ∂(μ ⊗ₘ K), ∀ᶠ n : ℕ in atTop, d n p < ε := by
    let S := ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n), {p | d n p < ε}
    have hS : MeasurableSet S := MeasurableSet.iUnion fun _ =>
      MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
        measurableSet_lt (hd n) measurable_const
    have he (p) : p ∈ S ↔ ∀ᶠ n : ℕ in atTop, d n p < ε := by simp [S, eventually_atTop]
    have hae : ∀ᵐ p ∂(μ ⊗ₘ K), p ∈ S := by
      refine Measure.ae_compProd_of_ae_ae (p := fun p => p ∈ S) hS ?_
      filter_upwards [h] with x hx
      change ∀ᵐ y ∂κ x, (x, y) ∈ S
      filter_upwards [hx] with y hy using (he (x, y)).mpr (hy.eventually_lt_const hε)
    exact hae.mono fun p hp => (he p).mp hp
  have hall := ae_all_iff.mpr fun k : ℕ => hsmall (1 / ((k : ℝ) + 1)) (by positivity)
  filter_upwards [hall] with p hp
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  filter_upwards [hp k] with n hn
  rw [dist_zero_right, Real.norm_of_nonneg dist_nonneg]
  exact hn.trans hk

end LedrappierYoung
