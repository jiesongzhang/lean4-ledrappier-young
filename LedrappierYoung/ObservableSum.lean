import LedrappierYoung.IntegratedVolume

/-!
# A scalar Lyapunov sum from the actual derivative iterates

For arbitrary invariant probabilities, the observable can be evaluated
on the given orbit. There is no need to evaluate an ergodic component
kernel to compute the integrand.
-/

open MeasureTheory ProbabilityTheory ErgodicTheory ErgodicTheory.Entropy Bundle Manifold Set Filter
open SmoothDynamics.ConditionalTower InvariantGraphs SmoothDynamics.Frame SmoothDynamics.PesinBlocks
open scoped Matrix.Norms.L2Operator Topology

namespace LedrappierYoung

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," X ")" => (fun x : X => TangentSpace I(d) x)

variable {d : ℕ} {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [ChartedSpace V(d) X] [IsManifold I(d) 1 X] [RiemannianBundle TX(d,X)]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X}

theorem IntegratedVolume.test (H : IntegratedVolume d μ T)
    {p : X → ℝ} (hp : AEMeasurable p μ)
    (hs : ∀ᵐ x ∂μ, ∀ᵐ y ∂ergodicComponentKernel μ T x,
      HasPositiveLyapunovSum d T y (p y)) :
    Integrable p μ ∧ ksEntropy μ T ≤ ((∫ x, p x ∂μ : ℝ) : EReal) ∧
    (ksEntropy μ T = ((∫ x, p x ∂μ : ℝ) : EReal) ↔
      ∀ᵐ x ∂μ, UnstableAC d (ergodicComponentKernel μ T x) T) := by
  obtain ⟨_, f, _, hi, _, he, hb, ha⟩ := H
  have h : p =ᵐ[μ] f := by
    refine ae_eq_of_ae_component_aemeasurable T hp ?_
    filter_upwards [hs, he] with x hx hy
    filter_upwards [hx, hy.2.2.1] with y h₁ h₂ using h₁.unique h₂
  rw [integral_congr_ae h]
  exact ⟨hi.congr h.symm, hb, ha⟩

theorem IntegratedVolume.test_pointwise (H : IntegratedVolume d μ T)
    {p : X → ℝ} (hp : AEMeasurable p μ)
    (hs : ∀ᵐ x ∂μ, HasPositiveLyapunovSum d T x (p x)) :
    Integrable p μ ∧ ksEntropy μ T ≤ ((∫ x, p x ∂μ : ℝ) : EReal) ∧
    (ksEntropy μ T = ((∫ x, p x ∂μ : ℝ) : EReal) ↔
      ∀ᵐ x ∂μ, UnstableAC d (ergodicComponentKernel μ T x) T) :=
  H.test hp (ae_ae_condExpKernel (MeasurableSpace.invariants_le T) hs)

theorem IntegratedVolume.test_statistic (H : IntegratedVolume d μ T)
    (a : Choice d X) (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm) :
    let p := volumeStatistic (gen a T) T
    Integrable p μ ∧ ksEntropy μ T ≤ ((∫ x, p x ∂μ : ℝ) : EReal) ∧
    (ksEntropy μ T = ((∫ x, p x ∂μ : ℝ) : EReal) ↔
      ∀ᵐ x ∂μ, UnstableAC d (ergodicComponentKernel μ T x) T) := by
  obtain ⟨_, hm, _, _⟩ := gen_spec a T.toEquiv hf hi measurable_id μ
  refine H.test (measurable_volumeStatistic T hm).aemeasurable ?_
  obtain ⟨_, _, _, he, _⟩ := H.1
  filter_upwards [he] with x hx
  obtain ⟨_, _, _, _, _, _, _, S, _⟩ := hx.2.2.2.1
  obtain ⟨z, hz⟩ := S.full.exists
  filter_upwards [S.volumeStatistic_eq a hx.1 hf hi hz, S.ae_hasPositiveLyapunovSum hz]
    with y hy hy'
  rwa [hy]


private theorem measurableSet_scalar_limit {Y : Type} [MeasurableSpace Y]
    {v : ℕ → Y → ℝ} {f : Y → ℝ} (hv : ∀ n, Measurable (v n)) (hf : Measurable f) :
    MeasurableSet {y | Tendsto (fun n => v n y) atTop (𝓝 (f y))} := by
  have he (y : Y) : Tendsto (fun n => v n y) atTop (𝓝 (f y)) ↔
      ∀ k : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → dist (v n y) (f y) < 1 / ((k : ℝ) + 1) := by
    rw [Metric.tendsto_nhds]
    constructor
    · exact fun h k => eventually_atTop.mp (h _ (by positivity))
    · intro h ε hε
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, hN⟩ := h k
      exact eventually_atTop.mpr ⟨N, fun n hn => (hN n hn).trans hk⟩
  simp_rw [he]
  rw [ofPred_forall]
  refine MeasurableSet.iInter fun k => ?_
  rw [ofPred_exists]
  refine MeasurableSet.iUnion fun N => ?_
  rw [ofPred_forall]
  refine MeasurableSet.iInter fun n => ?_
  by_cases hn : N ≤ n
  · simp only [hn, true_implies]
    exact measurableSet_lt ((hv n).dist hf) measurable_const
  · simp [hn]

/-- The limsup defining the statistic is an ordinary limit for the
original invariant probability, in every bounded Riemannian frame. -/
theorem ae_volume_limit (ht : MeasurePreserving T μ μ) (a : Choice d X)
    (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ =>
      Real.log (volumeEnvelope (backwardOrbitCLM (gen a T) T x (-(n : ℤ)))) / (n : ℝ))
      atTop (𝓝 (volumeStatistic (gen a T) T x)) := by
  obtain ⟨_, hm, _, _⟩ := gen_spec a T.toEquiv hf hi measurable_id μ
  let v (n : ℕ) (x : X) :=
    Real.log (volumeEnvelope (backwardOrbitCLM (gen a T) T x (-(n : ℤ)))) / (n : ℝ)
  have hv (n : ℕ) : Measurable (v n) :=
    (measurable_volumeEnvelope.comp (measurable_forwardOrbitCLM T hm n)).log.div measurable_const
  refine ae_of_ae_component T (measurableSet_scalar_limit hv (measurable_volumeStatistic T hm)) ?_
  filter_upwards [ae_ergodic_ergodicComponentKernel ht] with x hx
  obtain ⟨_, _, _, _, U, R⟩ := derivative_splitting a (T := T) hx hf hi
  obtain ⟨K, hK⟩ := generator_bound a hf hi
  have hK' (y : X) (_ : y ∈ U) : ‖gen a T y‖ ≤ max 1 K ∧ ‖(gen a T y)⁻¹‖ ≤ max 1 K :=
    ⟨(hK y).1.trans (le_max_right _ _), (hK y).2.trans (le_max_right _ _)⟩
  filter_upwards [R.volume_limit hx (le_max_left _ _) hK'] with y hy
  rwa [volumeStatistic_eq_of_tendsto hy]

end LedrappierYoung
