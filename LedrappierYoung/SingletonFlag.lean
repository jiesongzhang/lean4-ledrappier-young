import LedrappierYoung.FastPartitionTest
import LedrappierYoung.PartialFlag

/-!
# Singleton flags

When positive-rate backward leaves are trivial on a conull set, a single
point label works for every positive cutoff. Its present observation already
generates, and no extra information arrives in the next step.
-/

open MeasureTheory MeasurableSpace Set InvariantGraphs ErgodicTheory.Entropy
open InvariantGraphs.LedrappierYoung SmoothDynamics.FastLeaves

namespace LedrappierYoung

variable {X : Type} [mX : MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} {T : X ≃ X} {χ : ℝ}

/-- The weighted neighbourhood test is automatic when no two distinct
regular points lie on a common positive-rate backward leaf. -/
theorem singleton_fast [MetricSpace X] (hχ : 0 < χ)
    (h : ∃ Y : Set X, MeasurableSet Y ∧ (∀ᵐ x ∂μ, x ∈ Y) ∧ (∀ x, T x ∈ Y ↔ x ∈ Y) ∧
      ∀ x ∈ Y, ∀ y ∈ Y, ∀ b : ℝ, 0 < b → y ∈ leaf T b x → x = y) :
    FastPartition μ T χ (Fast.points X) := by
  obtain ⟨Y, _, hY, _, he⟩ := h
  refine ⟨Y, χ / 2, hY, half_pos hχ, half_lt_self hχ, ?_, ?_⟩
  · filter_upwards [hY] with x hx
    refine ⟨1, zero_lt_one, fun y hy hl _ => he x hx y hy _ (half_pos hχ) hl, ?_⟩
    intro y hxy
    change x = y at hxy
    subst y
    exact mem_self _ _ _
  · intro a _ _
    filter_upwards with x
    refine ⟨1, 1, zero_lt_one, zero_lt_one, ?_⟩
    intro y _ _ hxy n
    change x = y at hxy
    subst y
    rw [dist_self, one_mul]
    exact (scale_pos _ _).le

variable [IsProbabilityMeasure μ]

/-- For a bimeasurable automorphism the point observation is increasing
and generating and realizes the zero one-step cost. -/
theorem singleton_observation (ht : MeasurePreserving T μ μ) (hi : Measurable T.symm) :
    ObservationData μ T (Fast.points X) 0 := by
  constructor
  · rw [Fast.points_alg]
    let e : X ≃ᵐ X := ⟨T, ht.measurable, hi⟩
    exact e.measurableEmbedding.comap_eq.ge
  · rw [Fast.points_alg]
    apply le_trans _ le_eventuallyMeasurableSpace
    exact le_iSup_of_le 0 comap_id.ge
  · let P : Block X := ⟨Bool, inferInstance, inferInstance, inferInstance, fun _ => false,
      measurable_const⟩
    have hs := (points_refines T P).oneStep (μ := μ) ht.measurable
    rw [Fast.points_alg, condEntropy_full_eq_zero] at hs
    rw [Fast.points_alg]
    exact hs

/-- The entropy profile of the point flag vanishes at all levels. -/
theorem singleton_entropy (ht : MeasurePreserving T μ μ) (hi : Measurable T.symm) (i : ℕ) :
    flagEntropy μ T (fun _ => Fast.points X) i = 0 := by
  cases i with
  | zero => rfl
  | succ i =>
    exact IsLUB.csSup_eq (singleton_observation ht hi).step PartialEntropy.costs_nonempty

end LedrappierYoung
