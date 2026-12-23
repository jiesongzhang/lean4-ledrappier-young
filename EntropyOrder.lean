import GeometricBound

/-!
# Entropy order and transverse atomlessness for nested increasing partitions

Write A for the finer partition (the faster leaf) and B for the coarser one.
For a finite observation P of the next A-step, compare the cost of n letters
given A with the cost of revealing n+s steps of B. The latter leaves a
per-letter error bounded by H(P | T⁻ˢB). Taking n and then s to infinity
proves h(A) ≤ h(B) if the B-names recover the next A-step modulo null sets.
No comparison of local dimensions or pointwise masses enters this proof.

A separate argument shows that a strict increase in entropy forces the
distribution of finer labels given the coarser label to be atomless.
-/

open MeasureTheory MeasurableSpace Filter ErgodicTheory.Entropy
open InvariantGraphs.ConcreteEntropy
open scoped Topology

namespace InvariantGraphs

variable {X : Type} {A B : MeasurableSpace X} [mX : MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {a b : ℝ}

namespace PartialEntropy

variable {T : X → X} {ι : Type} [Fintype ι]

/-- A quantitative estimate, usable even when the B-names fail to generate. -/
theorem cost_le_add_residual (hA : A ≤ mX) (hBA : B ≤ A)
    (hincA : A ≤ A.comap T) (hincB : B ≤ B.comap T)
    (hcg : @CountablyGenerated X B) (hT : MeasurePreserving T μ μ)
    (hb : StepBound B μ T b) (P : MeasurePartition μ ι)
    (hP : generatedSigmaAlgebra μ P ≤ A.comap T) (s : ℕ) :
    condEntropy μ A P.cells ≤ b + condEntropy μ (B.comap T^[s]) P.cells := by
  have hB := hBA.trans hA
  apply rate_le_of_bounded_cost (C := (s : ℝ) * b)
  intro n
  have h : (n : ℝ) * condEntropy μ A P.cells ≤ condKsEntropySeq A T P n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      exact (add_le_add ih le_rfl).trans (nextA hA hincA hT P hP n)
  rw [condKsEntropySeq_def hT P n] at h
  refine (h.trans (condEntropy_mono_of_le hBA hA _)).trans ?_
  refine (revealLong hB hT hcg hb (ksJoin hT P n) (n+s)).trans ?_
  have hr : condKsEntropySeq (B.comap T^[n+s]) T P n ≤
      n * condEntropy μ (B.comap T^[s]) P.cells := by
    refine (letters (shifted_le hB hT _) hT P n).trans ?_
    have hsum : (∑ j ∈ Finset.range n, condEntropy μ (B.comap T^[n+s])
        ((ksJoin hT P 1).pulledBack (hT.iterate j)).cells) ≤
        ∑ _j ∈ Finset.range n, condEntropy μ (B.comap T^[s]) P.cells :=
      Finset.sum_le_sum fun j hj => eachLetter hB hincB hT P s n j (Finset.mem_range.mp hj)
    simpa using hsum
  rw [condKsEntropySeq_def hT P n] at hr
  rw [Nat.cast_add, add_mul, mul_add, add_right_comm]
  exact add_le_add (add_le_add le_rfl hr) le_rfl

/-- Order for nested increasing σ-algebras. It suffices for the B-names to
recover the next A-step, even if both live in a proper factor. -/
theorem oneStep_antitone (hA : A ≤ mX) (hBA : B ≤ A)
    (hincA : A ≤ A.comap T) (hincB : B ≤ B.comap T)
    (hcg : @CountablyGenerated X B) (hT : MeasurePreserving T μ μ)
    (hgen : A.comap T ≤ eventuallyMeasurableSpace (⨆ n : ℕ, B.comap T^[n]) (ae μ))
    (ha : OneStep A μ T a) (hb : OneStep B μ T b) : a ≤ b := by
  apply ha.2
  rintro _ ⟨P, rfl⟩
  let _ := P.P.index_nonempty
  have hl := shifted_le (hBA.trans hA) hT
  have hz := condEntropy_eq_zero_of_ae_measurable (iSup_le hl) P.P
    (fun i => hgen _ (P.coarser _ (measurableSet_generatedSigmaAlgebra_cell P.P i)))
  have ht := (tendsto_const_nhds (x := b)).add
    (condEntropy_tendsto_iSup _ (shifted_mono hincB) hl P.P)
  rw [hz, add_zero] at ht
  exact ge_of_tendsto' ht
    (cost_le_add_residual hA hBA hincA hincB hcg hT hb.bound P.P P.coarser)

/-- Antitonicity of the canonical real values for finite KS entropy. -/
theorem value_antitone (hA : A ≤ mX) (hBA : B ≤ A)
    (hincA : A ≤ A.comap T) (hincB : B ≤ B.comap T)
    (hcg : @CountablyGenerated X B) (hT : MeasurePreserving T μ μ)
    (hgen : mX ≤ eventuallyMeasurableSpace (⨆ n : ℕ, B.comap T^[n]) (ae μ))
    (hfin : ksEntropy μ T ≠ ⊤) : value A μ T ≤ value B μ T :=
  oneStep_antitone hA hBA hincA hincB hcg hT ((shifted_le hA hT 1).trans hgen)
    (oneStep_value hA hincA hT hfin) (oneStep_value (hBA.trans hA) hincB hT hfin)

end PartialEntropy

namespace ObservationData

variable {A B : Label X} {T : X → X}

/-- Enlarging a leaf increases its partial entropy. -/
theorem entropy_le (hT : MeasurePreserving T μ μ) (hBA : B.alg ≤ A.alg)
    (ha : ObservationData μ T A a) (hb : ObservationData μ T B b) : a ≤ b :=
  PartialEntropy.oneStep_antitone A.le hBA ha.inc hb.inc (CountablyGenerated.comap B.l)
    hT ((shifted_le A.le hT 1).trans hb.gen) ha.step hb.step

/-- Entropy increases along an entire nested flag. No geometric estimate
or terminal entropy identification is needed. -/
theorem monotone {L : ℕ → Label X} {h : ℕ → ℝ} {q : ℕ}
    (hT : MeasurePreserving T μ μ)
    (obs : ∀ i, 1 ≤ i → i ≤ q → ObservationData μ T (L i) (h i))
    (hn : ∀ i, 1 ≤ i → i < q → (L (i + 1)).alg ≤ (L i).alg) :
    MonotoneOn h (Set.Icc 1 q) := by
  apply monotoneOn_of_le_succ Set.ordConnected_Icc
  intro i _ hi hj
  exact entropy_le hT (hn i hi.1 hj.2) (obs i hi.1 hi.2) (obs (i + 1) hj.1 hj.2)

open SmoothDynamics.ConditionalCylinder SmoothDynamics.ConditionalTower

/-- A strict increase forces the finer leaf through the centre to have
zero coarse conditional mass. The product of that mass and the mass of
the fine n-cylinder is at most the mass of the coarse n-cylinder. -/
theorem ae_fiber_null (hT : Ergodic T μ) (hBA : B.alg ≤ A.alg)
    (ha : ObservationData μ T A a) (hb : ObservationData μ T B b) (hlt : a < b) :
    ∀ᵐ x ∂μ, B.law μ x {y | A.l y = A.l x} = 0 := by
  have hfac : Measurable[A.alg] B.l := measurable_iff_comap_le.mpr hBA
  filter_upwards [ha.step.rate hT A.meas ha.inc, hb.step.rate hT B.meas hb.inc,
      ae_real_inter_fiber (μ := μ) (a := B.l) A.meas hBA] with x hax hbx hx
  let c := (B.law μ x).real {y | A.l y = A.l x}
  have hc : c ≤ 0 := by
    by_contra! hp
    have hrate := (SmoothDynamics.GrowthTransport.hasRate_const hp).mul hax
    rw [zero_add] at hrate
    apply (neg_lt_neg hlt).not_ge
    apply hrate.le_of_bounded hbx zero_lt_one (Eventually.of_forall fun n => ?_)
    rw [one_mul]
    have hg := hx (atom T A.l x n) (measurableSet_atom hT.measurable A.meas x n)
    refine hg.symm.le.trans ?_
    refine measureReal_mono ?_
    intro y hy
    exact hfac.factorsThrough hy.1
  let := (B.disintegration μ).finite x
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    (le_antisymm hc measureReal_nonneg)

/-- One common full set of coarse centres works for *all* finer labels.
In particular, the pushforward of the coarse conditional by A.l has no
point masses, even for uncountable alphabets. -/
theorem all_fibers_null (hT : Ergodic T μ) (hBA : B.alg ≤ A.alg)
    (ha : ObservationData μ T A a) (hb : ObservationData μ T B b) (hlt : a < b) :
    ∀ᵐ x ∂μ, ∀ z : A.Y, B.law μ x {y | A.l y = z} = 0 := by
  have hnull := ae_fiber_null hT hBA ha hb hlt
  filter_upwards [ae_ae_condExpKernel B.le hnull, (B.disintegration μ).own] with x hx ho
  intro z
  by_contra hn
  have hev : ∀ᵐ y ∂B.law μ x, A.l y ≠ z := by
    filter_upwards [hx, ho] with y hy he
    intro e
    rw [e, he] at hy
    exact hn hy
  exact hn (measure_eq_zero_iff_ae_notMem.mpr hev)

/-- The transverse probability distribution has no point masses. -/
theorem transverse_nullSingletonClass (hT : Ergodic T μ) (hBA : B.alg ≤ A.alg)
    (ha : ObservationData μ T A a) (hb : ObservationData μ T B b) (hlt : a < b) :
    ∀ᵐ x ∂μ, NullSingletonClass ((B.law μ x).map A.l) := by
  filter_upwards [all_fibers_null hT hBA ha hb hlt] with x hx
  refine ⟨fun z => ?_⟩
  rw [Measure.map_apply A.meas (measurableSet_singleton z)]
  exact hx z

end ObservationData

namespace GeometricBound.Geometry

variable [MetricSpace X] {T : X ≃ X} {L : ℕ → Label X} {q : ℕ} {χ : ℕ → ℝ}
    (G : Geometry μ T L q χ) (hT : Ergodic T μ) (hq : 1 ≤ q)

include G hT hq

/-- Nonnegativity includes the first, fastest direction. -/
theorem entropy_nonneg (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ q) :
    0 ≤ entropy μ T L i :=
  PartialEntropy.oneStep_nonneg (G.observations hT hq i hi hi').step

/-- Nonnegative partial entropy increments along a nested flag. -/
theorem entropy_mono (hn : ∀ i, 1 ≤ i → i < q → (L (i+1)).alg ≤ (L i).alg) :
    MonotoneOn (entropy μ T L) (Set.Icc 1 q) :=
  ObservationData.monotone hT.toMeasurePreserving (G.observations hT hq) hn

end GeometricBound.Geometry

end InvariantGraphs
