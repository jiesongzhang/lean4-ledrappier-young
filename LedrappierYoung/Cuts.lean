import LedrappierYoung.ManyRates

/-!
# Cutting a finite tower at an intermediate factor

Knowing the whole future of the factor at level i leaves the faster factors
to be revealed. The tail records the whole level-i word, then uses the original
horizons for every faster factor. The level-i word costs nothing after
conditioning on the cut.
-/

open MeasureTheory Filter Set ErgodicTheory.Entropy
open SmoothDynamics.Subordinate SmoothDynamics.GrowthTransport
open SmoothDynamics.ConditionalPlaques SmoothDynamics.TwoSpeed
open InvariantGraphs.PartitionBridge InvariantGraphs.LedrappierYoung
open scoped Topology

namespace LedrappierYoung.Flag
noncomputable section

variable {I : Type} (F : Flag I)

def tail (i : ℕ) : Flag I where
  symbol j := F.symbol (i + j)
  refine j := F.refine (i + j)
  χ
    | 0 => F.χ 0
    | j+1 => F.χ (i+j+1)
  pos := F.pos
  mono := monotone_nat_of_le_succ (by
    rintro (_ | j)
    · exact F.mono (Nat.zero_le _)
    · exact F.mono (Nat.le_succ _))

variable {X : Type} [MeasurableSpace X] [MeasurableSpace I] [Fintype I] [StandardBorelSpace I]
    {T : X ≃ X} {p : X → I} (ht : Measurable T) (hp : Measurable p)

/-- Every mixed observation contains the entire slowest word. -/
theorem first_le_mixed (m n : ℕ) :
    (word ht ((F.measurable 0).comp hp) n).Coarser (F.mixed ht hp m n) := by
  induction m with
  | zero => exact fun _ _ h => h
  | succ i ih =>
    rw [mixed]
    exact fun _ _ h => ih (congrArg Prod.fst h)

/-- The full word determines every mixed observation. -/
theorem mixed_le_full (m n : ℕ) :
    (F.mixed ht hp m n).Coarser (word ht hp n) := by
  have h := word_coarser ht ((F.measurable m).comp hp) hp
    (fun _ _ h => congrArg (F.symbol m) h) (le_refl n)
  exact fun _ _ e => F.contained ht hp m n (h e)

/-- On a cut the restricted mixed cell agrees with the original one.
The slower symbols are already fixed at every time. -/
theorem tail_cell (i k n : ℕ) {x y : X}
    (he : fast T p (F.symbol i) y = fast T p (F.symbol i) x) :
    y ∈ ((F.tail i).mixed ht hp k n).cell x ↔ y ∈ (F.mixed ht hp (i+k) n).cell x := by
  induction k with
  | zero =>
    have h : y ∈ (word ht ((F.measurable i).comp hp) n).cell x :=
      funext fun j => congrFun (congrArg Prod.snd he) (j.val+1)
    exact iff_of_true h (F.contained ht hp i n h)
  | succ k ih =>
    rw [← Nat.add_assoc, mixed, mixed, Block.pair_cell, Block.pair_cell,
      mem_inter_iff, mem_inter_iff]
    exact and_congr ih Iff.rfl

variable [StandardBorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

theorem dimension_step (i : ℕ) :
    F.dimension ht hp μ (i+1) = F.dimension ht hp μ i +
      (F.entropy ht hp μ (i+1) - F.entropy ht hp μ i) / F.χ (i+1) := by
  unfold dimension
  rw [Finset.sum_range_succ, add_assoc]

theorem tail_dimension (i k : ℕ) :
    (F.tail i).dimension ht hp μ k = F.entropy ht hp μ i / F.χ 0 +
      (F.dimension ht hp μ (i+k) - F.dimension ht hp μ i) := by
  induction k with
  | zero =>
    rw [Nat.add_zero, sub_self, add_zero, dimension, Finset.range_zero, Finset.sum_empty, add_zero]
    rfl
  | succ k ih =>
    rw [dimension_step, ih, ← Nat.add_assoc, F.dimension_step ht hp μ (i+k)]
    change _ + ((F.entropy ht hp μ (i+k+1) - F.entropy ht hp μ (i+k)) / F.χ (i+k+1)) = _
    ring

/-- The partition fixing the past and the whole i-th factor process. -/
def cut (hi : Measurable T.symm) (i : ℕ) : InvariantGraphs.Label X :=
  fastLabel ht hi hp (F.measurable i)

omit [StandardBorelSpace X] in
theorem nested (hi : Measurable T.symm) (i : ℕ) :
    (F.cut ht hp hi i).alg ≤ (F.cut ht hp hi (i+1)).alg := by
  change fastAlg T p (F.symbol i) ≤ fastAlg T p (F.symbol (i+1))
  rw [fast_eq, fast_eq]
  refine sup_le_sup le_rfl (iSup_mono fun n => ?_)
  let u := fun x => F.symbol i (p (T^[n] x))
  let v := fun x => F.symbol (i+1) (p (T^[n] x))
  rintro _ ⟨s, _, rfl⟩
  refine ⟨v '' (u ⁻¹' s), (Set.to_countable _).measurableSet, ?_⟩
  ext x
  change v x ∈ v '' (u ⁻¹' s) ↔ u x ∈ s
  exact ⟨fun ⟨y, hy, he⟩ => (show u y = u x from F.refine i he) ▸
    (show u y ∈ s from hy), fun hx => ⟨x, hx, rfl⟩⟩

variable {ht μ}

theorem cut_observation (hT : MeasurePreserving T μ μ) (hi : Measurable T.symm)
    {s : Set X} (hs : MeasurableSet s) (hfull : ∀ᵐ x ∂μ, x ∈ s)
    (hgen : InjOn (fun x (n : ℕ) => past T p (T^[n] x)) s) (i : ℕ) :
    InvariantGraphs.ObservationData μ T (F.cut hT.measurable hp hi i)
      (pastEntropy μ hT.measurable hp - F.entropy hT.measurable hp μ i) := by
  have he := InvariantGraphs.FactorSplit.past_eq_add hT hi hp (F.measurable i)
  rw [he, entropy, add_comm, add_sub_cancel_right]
  exact fast_observation_on hT.measurable hi hp (F.measurable i) hs hfull hgen

end
end LedrappierYoung.Flag
