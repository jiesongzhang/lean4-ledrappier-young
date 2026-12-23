import LedrappierYoung.Insertion
import ConditionalDimension

/-!
# Mixed words at any finite number of expansion rates

We index the observations from slow to fast. At stage i, the observation
refines all the slower ones, but runs only until time ⌊n χ₀ / χᵢ⌋. The
probability theorem uses only ergodicity and refinement. For a dimension
statement we require the mixed words to fit balls inside the initial past
atom. No comparison of conditional masses is assumed.
-/

open MeasureTheory Filter Set ErgodicTheory.Entropy
open SmoothDynamics.Subordinate SmoothDynamics.GrowthTransport
open SmoothDynamics.ConditionalPlaques SmoothDynamics.TwoSpeed
open InvariantGraphs.PartitionBridge InvariantGraphs.LedrappierYoung
open scoped Topology

namespace LedrappierYoung

/-- Only a finite prefix through level m is used. A finite list can be
extended constantly after the last index. Equal speeds are permitted. -/
structure Flag (I : Type) where
  symbol : ℕ → I → I
  refine : ∀ i, Function.FactorsThrough (symbol i) (symbol (i+1))
  χ : ℕ → ℝ
  pos : 0 < χ 0
  mono : Monotone χ

namespace Flag
noncomputable section

variable {I : Type} (F : Flag I)

/-- Number of symbols needed to reach the scale of the slowest process. -/
def horizon (i n : ℕ) := ⌊F.χ 0 / F.χ i * n⌋₊

theorem positive (i : ℕ) : 0 < F.χ i := F.pos.trans_le (F.mono (Nat.zero_le i))

theorem horizon_zero (n : ℕ) : F.horizon 0 n = n := by
  rw [horizon, div_self F.pos.ne', one_mul, Nat.floor_natCast]

theorem horizon_anti (n : ℕ) : Antitone (fun i => F.horizon i n) := by
  intro i j hij
  exact Nat.floor_mono (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left F.pos.le (F.positive i) (F.mono hij)) (Nat.cast_nonneg _))

theorem horizon_le (i n : ℕ) : F.horizon i n ≤ n :=
  (F.horizon_anti n (Nat.zero_le i)).trans_eq (F.horizon_zero n)

theorem horizon_limit (i : ℕ) : Tendsto (F.horizon i) atTop atTop :=
  tendsto_nat_floor_mul_atTop _ (div_pos F.pos (F.positive i))

theorem time_fraction (i : ℕ) :
    Tendsto (fun n => (F.horizon i n : ℝ) / n) atTop (𝓝 (F.χ 0 / F.χ i)) :=
  (tendsto_nat_floor_mul_div_atTop (div_pos F.pos (F.positive i)).le).comp
    tendsto_natCast_atTop_atTop

variable {X : Type} [MeasurableSpace X] [MeasurableSpace I] [Fintype I] [StandardBorelSpace I]
  {T : X ≃ X} {p : X → I} (ht : Measurable T) (hp : Measurable p)

theorem measurable (i : ℕ) : Measurable (F.symbol i) := measurable_of_countable _

/-- At level zero the slow word has the full length n. -/
def mixed : ℕ → ℕ → Block X
  | 0, n => word ht ((F.measurable 0).comp hp) n
  | i+1, n => (mixed i n).pair (word ht ((F.measurable (i+1)).comp hp) (F.horizon (i+1) n))

theorem contains (i n : ℕ) :
    (word ht ((F.measurable i).comp hp) (F.horizon i n)).Coarser (F.mixed ht hp i n) := by
  cases i with
  | zero => rw [horizon_zero, mixed]; exact fun _ _ h => h
  | succ i => rw [mixed]; exact fun _ _ h => congrArg Prod.snd h

theorem contained (i n : ℕ) :
    (F.mixed ht hp i n).Coarser (word ht ((F.measurable i).comp hp) n) := by
  induction i with
  | zero => rw [mixed]; exact fun _ _ h => h
  | succ i ih =>
    rw [mixed]
    have he := word_coarser ht ((F.measurable i).comp hp) ((F.measurable (i+1)).comp hp)
      (fun _ _ e => F.refine i e) (le_refl n)
    have ht' := word_coarser ht ((F.measurable (i+1)).comp hp) ((F.measurable (i+1)).comp hp)
      (fun _ _ e => e) (F.horizon_le (i+1) n)
    exact fun _ _ h => Prod.ext (ih (he h)) (ht' h)

variable [StandardBorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

/-- Entropy rate of each finite factor process, in nats. -/
def entropy (i : ℕ) : ℝ := pastEntropy μ ht ((F.measurable i).comp hp)

/-- The first summand corresponds to the slowest coordinate. -/
def dimension (m : ℕ) : ℝ :=
  F.entropy ht hp μ 0 / F.χ 0 +
    ∑ i ∈ Finset.range m, (F.entropy ht hp μ (i+1) - F.entropy ht hp μ i) / F.χ (i+1)

variable {μ ht hp}

theorem entropy_mono (ht : Ergodic T μ) (hi : Measurable T.symm) (hp : Measurable p) :
    Monotone (F.entropy ht.measurable hp μ) := by
  apply monotone_nat_of_le_succ
  intro i
  obtain ⟨x, hx, hy⟩ := ((factor_rate ht hi hp (F.measurable i)).and
    (factor_rate ht hi hp (F.measurable (i+1)))).exists
  apply neg_le_neg_iff.mp
  apply hy.le_of_bounded hx zero_lt_one
  refine Eventually.of_forall fun n => ?_
  rw [one_mul]
  exact measureReal_mono fun _ h => word_coarser ht.measurable
    ((F.measurable i).comp hp) ((F.measurable (i+1)).comp hp)
    (fun _ _ e => F.refine i e) (le_refl n) h

/-- **Conditional Shannon–McMillan formula for a finite tower of factors.**
No ball estimates, independence, or generating partition is required. -/
theorem mixed_rate (ht : Ergodic T μ) (hi : Measurable T.symm) (hp : Measurable p) (m : ℕ) :
    ∀ᵐ x ∂μ, HasRate (fun n => (F.mixed ht.measurable hp m n).mass (past T p) μ x)
      (-(F.χ 0 * F.dimension ht.measurable hp μ m)) := by
  induction m with
  | zero =>
    simp only [dimension, Finset.range_zero, Finset.sum_empty, add_zero,
      mul_div_cancel₀ _ F.pos.ne', mixed]
    exact factor_rate ht hi hp (F.measurable 0)
  | succ i ih =>
    have hs (n : ℕ) := word_coarser ht.measurable ((F.measurable i).comp hp)
      ((F.measurable i).comp hp) (fun _ _ e => e) (F.horizon_anti n (Nat.le_succ i))
    have hc (n : ℕ) :
        (word ht.measurable ((F.measurable i).comp hp) (F.horizon (i+1) n)).Coarser
          (F.mixed ht.measurable hp i n) :=
      fun _ _ h => hs n (F.contains ht.measurable hp i n h)
    have h := insert_word ht hi hp (F.measurable i) (F.measurable (i+1)) (F.refine i)
      (F.horizon_le (i+1)) (F.horizon_limit (i+1)) (F.time_fraction (i+1))
      hc (F.contained ht.measurable hp i) ih
    have eq : F.χ 0 * F.dimension ht.measurable hp μ (i+1) =
        F.χ 0 * F.dimension ht.measurable hp μ i +
          F.χ 0 / F.χ (i+1) *
            (F.entropy ht.measurable hp μ (i+1) - F.entropy ht.measurable hp μ i) := by
      unfold dimension
      rw [Finset.sum_range_succ]
      ring
    rw [eq]
    exact h

variable [MetricSpace X] [BorelSpace X] [SecondCountableTopology X]

/-- **Exact dimension under a metric inclusion hypothesis.** Both the
positive-set and the full-set Hausdorff dimensions are recovered. -/
theorem exact (ht : Ergodic T μ) (hi : Measurable T.symm) (hp : Measurable p) (m : ℕ)
    (hf : ∀ᵐ x ∂μ, Fits (past T p) x
      (fun n => (F.mixed ht.measurable hp m n).cell x) (F.χ 0)) :
    ∀ᵐ x ∂μ, Exact (law μ (past T p) x) (F.dimension ht.measurable hp μ m) := by
  have ha := measurable_past hi hp
  have h := SmoothDynamicsErgodic.dimension_of_fits ha F.pos hf (F.mixed_rate ht hi hp m)
  rw [mul_div_cancel_left₀ _ F.pos.ne'] at h
  exact SmoothDynamicsErgodic.exact_on_plaques ha h

end
end Flag
end LedrappierYoung
