import LedrappierYoung.ComponentRates
import LedrappierYoung.GeneratingSequence

/-!
# The entropy of an invariant probability as a component integral

The same increasing sequence of finite partitions computes entropy for
the original measure and almost every ergodic component. Thus monotone
convergence applies even when the system entropy is infinite.
-/

open MeasureTheory Filter ErgodicTheory.Entropy ProbabilityTheory
open scoped ENNReal

namespace LedrappierYoung

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X}

/-- Transfer a conull assertion to almost every ergodic component.
The assertion itself need not be measurable. -/
theorem ae_component_of_ae (T : X → X) {p : X → Prop} (hp : ∀ᵐ x ∂μ, p x) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂ergodicComponentKernel μ T x, p y := by
  apply Measure.ae_ae_of_ae_comp
  rw [ergodicComponentKernel_comp_self]
  exact hp

/-- The component entropy is measurable up to a null set and its
Lebesgue integral equals the KS entropy of the original system. -/
theorem ksEntropy_disintegration (ht : MeasurePreserving T μ μ) :
    AEMeasurable (fun x => (ksEntropy (ergodicComponentKernel μ T x) T).toENNReal) μ ∧
    (ksEntropy μ T).toENNReal =
      ∫⁻ x, (ksEntropy (ergodicComponentKernel μ T x) T).toENNReal ∂μ := by
  let K := ergodicComponentKernel μ T
  let F := fun (n : ℕ) (x : X) => ENNReal.ofReal (ksEntropyPartition T (cgFin X (K x) n))
  have hmp := ae_measurePreserving_ergodicComponentKernel ht
  have hpart (n : ℕ) := component_partition_rates ht (fun ν => cgFin X ν n) (fun _ => rfl)
  have hm (n : ℕ) : AEMeasurable (F n) μ :=
    (hpart n).1.aemeasurable.ennreal_ofReal
  have hs : (fun x => (ksEntropy (K x) T).toENNReal) =ᵐ[μ] fun x => ⨆ n, F n x :=
    hmp.mono fun _ hx => ksEntropy_toENNReal_eq_iSup_cgFin hx
  refine ⟨(AEMeasurable.iSup hm).congr hs.symm, ?_⟩
  rw [ksEntropy_toENNReal_eq_iSup_cgFin ht, lintegral_congr_ae hs,
    lintegral_iSup' hm (hmp.mono fun _ hx => monotone_ksEntropy_cgFin hx)]
  apply iSup_congr
  intro n
  rw [(hpart n).2]
  exact ofReal_integral_eq_lintegral_ofReal (hpart n).1
    (hmp.mono fun x hx => ksEntropyPartition_nonneg hx (cgFin X (K x) n))

/-- Ergodic decomposition of KS entropy on a standard Borel space. -/
theorem ksEntropy_eq_lintegral_components (ht : MeasurePreserving T μ μ) :
    ksEntropy μ T =
      ((∫⁻ x, (ksEntropy (ergodicComponentKernel μ T x) T).toENNReal ∂μ) : EReal) := by
  rw [← (ksEntropy_disintegration ht).2, EReal.coe_toENNReal (ksEntropy_nonneg ht)]

end LedrappierYoung
