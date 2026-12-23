import ConditionalDimension

/-!
# A conditional Ledrappier–Young formula for an arbitrary finite flag

The partitions are increasing and nested, and their names separate points
modulo null sets. The last partition records the past of a finite observation.
The geometric assumption `GeometricBound.Geometry.compare` compares masses of
balls and cylinders on successive plaques, with subexponential losses.
Deriving this comparison for smooth Lyapunov flags remains a separate problem.

Level zero has entropy and dimension zero. Every positive level uses the
conditional law of the given label and the supremum of its actual one-step
conditional entropies. All levels share one conull set of centres.
-/

open MeasureTheory ErgodicTheory.Entropy SmoothDynamicsErgodic

namespace InvariantGraphs.LedrappierYoung

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ X} {L : ℕ → Label X}
    {q : ℕ} {χ : ℕ → ℝ}

/-- The entropy of a labelled flag, with the initial value set to zero. -/
noncomputable def flagEntropy (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X ≃ X) (L : ℕ → Label X) : ℕ → ℝ :=
  dimProfile (GeometricBound.entropy μ T L)

/-- The increment identities, conditional Hausdorff dimensions and total
entropy of a finite flag. The term indexed by j in the two sums records
the transition from level j to level j+1. -/
structure FlagFormula (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X ≃ X) (L : ℕ → Label X) (q : ℕ) (χ δ : ℕ → ℝ) : Prop where
  zero : δ 0 = 0
  observations : ∀ i, 1 ≤ i → i ≤ q → ObservationData μ T (L i) (flagEntropy μ T L i)
  endpoint : (flagEntropy μ T L q : EReal) = ksEntropy μ T
  step : ∀ i, i < q → flagEntropy μ T L (i+1) - flagEntropy μ T L i =
    χ (i+1) * (δ (i+1) - δ i)
  nonneg : ∀ i, i < q → 0 ≤ δ (i+1) - δ i
  total : ksEntropy μ T =
    ((∑ j ∈ Finset.range q, χ (j+1) * (δ (j+1) - δ j) : ℝ) : EReal)
  dimension : ∀ i, i ≤ q → δ i =
    ∑ j ∈ Finset.range i, (flagEntropy μ T L (j+1) - flagEntropy μ T L j) / χ (j+1)
  exact : ∀ᵐ x ∂μ, ∀ i, 1 ≤ i → i ≤ q → Exact ((L i).law μ x) (δ i)
  transverse : ∀ i, 1 ≤ i → i < q → δ i < δ (i+1) →
    ∀ᵐ x ∂μ, NullSingletonClass (((L (i+1)).law μ x).map (L i).l)

/-- A finite positive-rate flag satisfying the geometric mass comparisons
has exact conditional dimensions. Their nonnegative increments recover KS
entropy. A positive increment between two positive levels forces the finer
labels to have an atomless distribution under the coarser conditional law. -/
theorem finite_flag [BorelSpace X] [SecondCountableTopology X]
    (G : GeometricBound.Geometry μ T L q χ) (hT : Ergodic T μ) (hq : 1 ≤ q)
    (hχ : ∀ i, 1 ≤ i → i ≤ q → 0 < χ i)
    (hn : ∀ i, 1 ≤ i → i < q → (L (i+1)).alg ≤ (L i).alg) :
    ∃ δ : ℕ → ℝ, FlagFormula μ T L q χ δ := by
  obtain ⟨d, hd, hincr⟩ := (G.rates hT hq).realize hχ
  let δ := dimProfile d
  let h := flagEntropy μ T L
  have h0 : h 0 = 0 := rfl
  have d0 : δ 0 = 0 := rfl
  have he (i : ℕ) (hi : 1 ≤ i) : h i = GeometricBound.entropy μ T L i := by
    simp only [h, flagEntropy, dimProfile, ite_eq_right (Nat.ne_of_gt hi)]
  have obs (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ q) : ObservationData μ T (L i) (h i) := by
    rw [he i hi]
    exact G.observations hT hq i hi hi'
  have endpoint : (h q : EReal) = ksEntropy μ T := by
    rw [he q hq, G.last hT hq]
  have step (i : ℕ) (hi : i < q) :
      h (i+1) - h i = χ (i+1) * (δ (i+1) - δ i) :=
    hincr (i+1) (Nat.succ_pos _) hi
  refine ⟨δ, d0, obs, endpoint, step, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    apply (mul_nonneg_iff_of_pos_left (hχ (i+1) (Nat.succ_pos _) hi)).mp
    rw [← step i hi]
    apply sub_nonneg.mpr
    cases i with
    | zero =>
      rw [h0]
      exact PartialEntropy.oneStep_nonneg (obs 1 le_rfl hi).step
    | succ i =>
      exact ObservationData.entropy_le hT.toMeasurePreserving (hn _ (Nat.succ_pos _) hi)
        (obs _ (Nat.succ_pos _) (Nat.le_of_lt hi)) (obs _ (Nat.succ_pos _) hi)
  · rw [← endpoint]
    apply congrArg (fun t : ℝ => (t : EReal))
    calc
      h q = ∑ j ∈ Finset.range q, (h (j+1) - h j) := by
        rw [Finset.sum_range_sub, h0, sub_zero]
      _ = _ := Finset.sum_congr rfl fun j hj => step j (Finset.mem_range.mp hj)
  · intro i hi
    calc
      δ i = ∑ j ∈ Finset.range i, (δ (j+1) - δ j) := by
        rw [Finset.sum_range_sub, d0, sub_zero]
      _ = _ := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' := (Finset.mem_range.mp hj).trans_le hi
        exact (div_eq_iff (hχ _ (Nat.succ_pos _) hj').ne').mpr
          ((step j hj').trans (mul_comm _ _)) |>.symm
  · refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun hi => ae_all_iff.mpr fun hi' => ?_
    have de : δ i = d i := by simp [δ, dimProfile, Nat.ne_of_gt hi]
    rw [de]
    exact exact_on_plaques (L i).meas (hd i hi hi')
  · intro i hi hi' hlt
    apply ObservationData.transverse_nullSingletonClass hT (hn i hi hi')
      (obs i hi hi'.le) (obs (i+1) (Nat.succ_pos _) hi')
    exact sub_pos.mp ((step i hi').symm ▸
      mul_pos (hχ _ (Nat.succ_pos _) hi') (sub_pos.mpr hlt))

end InvariantGraphs.LedrappierYoung
