import InvariantGraphs.Partitions
import PaperLib.Probability.Ergodic.ErgodicDecomposition
import SmoothDynamics.ConditionalTower
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Ergodic components of asymptotic orbits

Backward Birkhoff averages recover the integrals of a countable dense
family of continuous functions on one conull set. On asymptotic pairs
in that set the averages agree in the limit, so the two component
measures coincide.
-/

open MeasureTheory ProbabilityTheory Filter Set InvariantGraphs
open SmoothDynamics.ConditionalTower
open scoped Topology

namespace LedrappierYoung

private theorem component_inverse {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (T : X ≃ᵐ X) (x : X) :
    ergodicComponentKernel μ T.symm x = ergodicComponentKernel μ T x := by
  have hle (S : X ≃ᵐ X) : MeasurableSpace.invariants S ≤ MeasurableSpace.invariants S.symm := by
    intro s hs
    obtain ⟨hm, he⟩ := MeasurableSpace.measurableSet_invariants.mp hs
    refine MeasurableSpace.measurableSet_invariants.mpr ⟨hm, Set.ext fun z => ?_⟩
    have h : S (S.symm z) ∈ s ↔ S.symm z ∈ s := Set.ext_iff.mp he (S.symm z)
    rw [S.apply_symm_apply] at h
    exact h.symm
  have hi : MeasurableSpace.invariants T.symm = MeasurableSpace.invariants T :=
    le_antisymm (hle T.symm) (hle T)
  rw [ergodicComponentKernel_apply, ergodicComponentKernel_apply, hi]

variable {X : Type} [MetricSpace X] [CompactSpace X]

private theorem asymptotic_birkhoff {F : X → X} {x y : X}
    (hxy : Tendsto (fun n : ℕ => dist (F^[n] x) (F^[n] y)) atTop (𝓝 0)) (f : C(X, ℝ)) :
    Tendsto (fun n => birkhoffAverage ℝ F f n x - birkhoffAverage ℝ F f n y) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => f (F^[n] x) - f (F^[n] y)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous f.continuous) ε hε
    filter_upwards [hxy.eventually_lt_const hδ] with n hn
    rw [dist_zero_right, ← dist_eq_norm]
    exact h hn
  have hc := ht.cesaro
  simp only [Finset.sum_sub_distrib, mul_sub] at hc
  exact hc

variable [MeasurableSpace X] [BorelSpace X]

private theorem test_integrable (μ : Measure X) [IsProbabilityMeasure μ] (f : C(X, ℝ)) :
    Integrable f μ :=
  Integrable.of_bound f.continuous.measurable.aestronglyMeasurable ‖f‖
    (ae_of_all _ f.norm_coe_le_norm)

private theorem continuous_test_integral (μ : Measure X) [IsProbabilityMeasure μ] :
    Continuous (fun f : C(X, ℝ) => ∫ z, f z ∂μ) := by
  suffices LipschitzWith 1 (fun f : C(X, ℝ) => ∫ z, f z ∂μ) from this.continuous
  refine LipschitzWith.of_dist_le_mul fun f g => ?_
  change dist (∫ z, f z ∂μ) (∫ z, g z ∂μ) ≤ (1 : ℝ) * dist f g
  rw [one_mul, dist_eq_norm, dist_eq_norm,
    ← integral_sub (test_integrable μ f) (test_integrable μ g)]
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := fun z => f z - g z)
    (C := ‖f - g‖) (ae_of_all _ (f - g).norm_coe_le_norm)
  rwa [probReal_univ, mul_one] at h

variable {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X}

/-- A common conull set works for all backward asymptotic pairs.
The inverse transformation need only be measurable. -/
theorem asymptotic_component (ht : MeasurePreserving T μ μ) :
    ∃ Y : Set X, MeasurableSet Y ∧ (∀ᵐ x ∂μ, x ∈ Y) ∧ ∀ x ∈ Y, ∀ y ∈ Y,
      Tendsto (fun n : ℕ => dist (T.symm^[n] x) (T.symm^[n] y)) atTop (𝓝 0) →
        ergodicComponentKernel μ T x = ergodicComponentKernel μ T y := by
  let D := TopologicalSpace.denseSeq C(X, ℝ)
  have hd : DenseRange D := TopologicalSpace.denseRange_denseSeq _
  let K := ergodicComponentKernel μ T
  let P (x : X) := ∀ j : ℕ, Tendsto (fun n => birkhoffAverage ℝ T.symm (D j) n x)
    atTop (𝓝 (∫ z, D j z ∂K x))
  have hp : ∀ᵐ x ∂μ, P x := by
    refine ae_all_iff.mpr fun j => ?_
    filter_upwards [ae_tendsto_birkhoffAverage_integral_ergodicComponentKernel (ht.symm T)
      (test_integrable μ (D j))] with x hx
    rwa [component_inverse] at hx
  obtain ⟨N, hsub, hm, hn⟩ := exists_measurable_superset_of_null (ae_iff.mp hp)
  have good (x : X) (hx : x ∈ Nᶜ) : P x := of_not_not fun h => hx (hsub h)
  refine ⟨Nᶜ, hm.compl, measure_eq_zero_iff_ae_notMem.mp hn, ?_⟩
  intro x hx y hy hxy
  let Z := {f : C(X, ℝ) | (∫ z, f z ∂K x) = ∫ z, f z ∂K y}
  have hZ : IsClosed Z := isClosed_eq (continuous_test_integral (K x))
    (continuous_test_integral (K y))
  have hD : range D ⊆ Z := by
    rintro _ ⟨j, rfl⟩
    exact sub_eq_zero.mp (tendsto_nhds_unique ((good x hx j).sub (good y hy j))
      (asymptotic_birkhoff (F := T.symm) hxy (D j)))
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  exact closure_minimal hD hZ (hd (⟨f, f.continuous⟩ : C(X, ℝ)))

/-- Conditioning along backward asymptotic fibres preserves the
ergodic component of almost every point. -/
theorem ae_component_eq_of_asymptotic (ht : MeasurePreserving T μ μ) {Q : Label X}
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂Q.law μ x,
      Tendsto (fun n : ℕ => dist (T.symm^[n] x) (T.symm^[n] y)) atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂Q.law μ x,
      ergodicComponentKernel μ T y = ergodicComponentKernel μ T x := by
  obtain ⟨_, _, hY, he⟩ := asymptotic_component ht
  filter_upwards [hY, ae_ae_condExpKernel Q.le hY, h] with x hx hy ha
  filter_upwards [hy, ha] with y hy' hxy
  exact (he x hx y hy' hxy).symm

end LedrappierYoung
