import LedrappierYoung.KernelUniqueness
import LedrappierYoung.KernelEntropy
import LedrappierYoung.AsymptoticCoupling
import LedrappierYoung.CoboundaryCost

/-!
# Equality in the reference entropy bound

The candidate probabilities are supported on the label fibres and
are equivariant after restriction to a next atom and normalization.
If their mean log cost is the partial entropy, the mixture of these
probabilities is invariant. Backward asymptoticity then identifies the
mixture, and uniqueness of disintegration identifies the kernels.
-/

open MeasureTheory ProbabilityTheory Filter Set InvariantGraphs
open scoped Topology ENNReal

namespace LedrappierYoung

variable {X : Type} [MetricSpace X] [mX : MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X} {L : Label X} {h : ℝ}

/-- The measure on a next atom is a scalar multiple of the pullback
of the probability at the next centre. The last hypothesis concerns
typical pairs for the reference probabilities themselves. -/
structure ReferenceLaw (μ : Measure X) (T : X ≃ᵐ X) (L : Label X)
    (κ : @Kernel X X L.alg mX) : Prop where
  fibre : ∀ᵐ x ∂μ, ∀ᵐ y ∂κ x, L.l y = L.l x
  positive : ∀ᵐ x ∂μ, 0 < (κ x).real {y | L.l (T y) = L.l (T x)}
  step : ∀ᵐ x ∂μ, ∀ s : Set X, MeasurableSet s →
    κ x (T ⁻¹' s ∩ {y | L.l (T y) = L.l (T x)}) =
      κ (T x) s * κ x {y | L.l (T y) = L.l (T x)}
  asymptotic : ∀ᵐ x ∂μ, ∀ᵐ y ∂κ x, Tendsto
    (fun n : ℕ => dist (T.symm^[n] x) (T.symm^[n] y)) atTop (𝓝 0)

variable {κ : @Kernel X X L.alg mX} [IsMarkovKernel κ]

/-- Almost sure agreement on the observed next atom suffices. The
averaged kernel is invariant because it dominates its own pullback
on every measurable set and the masses of the two measures agree. -/
theorem ReferenceLaw.eq_of_step (R : ReferenceLaw μ T L κ) (ht : MeasurePreserving T μ μ)
    (he : ∀ᵐ x ∂μ, κ x {y | L.l (T y) = L.l (T x)} =
      L.law μ x {y | L.l (T y) = L.l (T x)}) :
    ∀ᵐ x ∂μ, κ x = L.law μ x := by
  let K := κ.comap id (measurable_id'' L.le)
  let ν := K ∘ₘ μ
  have hmix (s : Set X) (hs : MeasurableSet s) : ν s = ∫⁻ x, κ x s ∂μ :=
    Measure.bind_apply hs K.aemeasurable
  have hle : ν ≤ Measure.map T ν := by
    refine Measure.le_intro fun s hs _ => ?_
    rw [Measure.map_apply T.measurable hs, hmix _ (T.measurable hs)]
    refine le_trans (le_of_eq ?_)
      (lintegral_fibre_ratio_le (μ := μ) (L := L) κ (L.meas.comp T.measurable)
        (T.measurable hs))
    calc
      ν s = ∫⁻ x, κ x s ∂Measure.map T μ := by rw [ht.map_eq, hmix s hs]
      _ = ∫⁻ x, κ (T x) s ∂μ := lintegral_map (K.measurable_coe hs) T.measurable
      _ = _ := by
        apply lintegral_congr_ae
        filter_upwards [R.step, R.positive, he] with x hx hp hq
        specialize hx s hs
        change κ (T x) s = κ x (T ⁻¹' s ∩ {y | L.l (T y) = L.l (T x)}) /
          L.law μ x {y | L.l (T y) = L.l (T x)}
        rw [← hq, hx]
        exact (ENNReal.mul_div_cancel_right (ENNReal.toReal_pos_iff.mp hp).1.ne'
          (measure_ne_top _ _)).symm
  have hν : MeasurePreserving T ν ν :=
    ⟨T.measurable, (Measure.eq_of_le_of_measure_univ_eq hle (by
      rw [Measure.map_apply T.measurable MeasurableSet.univ, preimage_univ])).symm⟩
  have heq := eq_of_asymptotic_coupling (κ := K) ht hν hmix R.asymptotic
  exact eq_law_of_mixture (L := L) κ (fun s hs => heq ▸ hmix s hs) R.fibre

/-- A measurable log-normalizer may be unbounded and nonintegrable. -/
theorem ReferenceLaw.entropy_iff (R : ReferenceLaw μ T L κ) (ht : MeasurePreserving T μ μ)
    (hs : ConcreteEntropy.OneStep L.alg μ T h)
    {J g : X → ℝ} (hJ : Integrable J μ) (hg : Measurable g)
    (hcost : ∀ᵐ x ∂μ, Real.log ((κ x).real {y | L.l (T y) = L.l (T x)}) =
      -J x + g (T x) - g x) :
    h = (∫ x, J x ∂μ) ↔ ∀ᵐ x ∂μ, κ x = L.law μ x := by
  obtain ⟨hi, hc⟩ := log_cost_of_measurable_normalizer
    (q := fun x => (κ x).real {y | L.l (T y) = L.l (T x)})
    ht hJ hg (ae_of_all _ fun _ => ⟨measureReal_nonneg, measureReal_le_one⟩) hcost
  constructor
  · intro he
    apply R.eq_of_step ht
    exact ae_step_eq_of_cost (L := L) κ T.measurable hs R.positive hi (hc.trans (congrArg Neg.neg he.symm))
  · intro he
    obtain ⟨_, _, hinfo⟩ := hs.information L.le (L.meas.comp T.measurable)
      MeasurableSpace.comap_comp.symm
    apply neg_injective
    refine hinfo.symm.trans (Eq.trans (integral_congr_ae ?_) hc)
    filter_upwards [he] with x hx
    rw [hx]
    rfl

end LedrappierYoung
