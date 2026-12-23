import LedrappierYoung.Separation
import SmoothDynamicsErgodic.Recovery
import SmoothDynamicsErgodic.Approximate

/-!
# Entropy increments from transverse resolution in measure

The same code is used throughout a word. At each time it need only
resolve the coordinate within a coarse fibre on a set of large measure.
The exceptional sets may vary with time. No bound on their union is used.
-/

open Filter MeasureTheory MeasurableSpace Set InvariantGraphs ErgodicTheory.Entropy
open InvariantGraphs.PartitionBridge SmoothDynamicsErgodic
open SmoothDynamics.GrowthTransport

namespace LedrappierYoung

variable {X : Type} [mX : MeasurableSpace X] {Z : Type} [MetricSpace Z]

/-- At time j the receiver knows the coarse label there and the code
recorded at time zero. The good set U is in time-j coordinates. -/
def Resolves (μ : Measure X) (T : X → X) (L : Label X) (π : X → Z) (c : ℝ) : Prop :=
  ∀ d > 0, ∀ b > 0, ∃ Q : ℕ → Block X, Block.Budget Q c ∧
    ∀ᶠ n in atTop, ∀ j < n, ∃ U : Set X, MeasurableSet U ∧ μ.real Uᶜ < b ∧
      ∀ x y, T^[j] x ∈ U → T^[j] y ∈ U → L.l (T^[j] x) = L.l (T^[j] y) →
        (Q n).read x = (Q n).read y → dist (π (T^[j] x)) (π (T^[j] y)) < d

variable [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X}
    {L F : Label X} {π : X → Z} {c : ℝ} [MeasurableSpace Z] [BorelSpace Z]
    [SecondCountableTopology Z]

/-- Finite approximations of the fine label can be recovered with
arbitrarily small conditional entropy at each time. -/
theorem Resolves.recover (h : Resolves μ T L π c) (ht : MeasurePreserving T μ μ)
    (hp : Measurable π) (R : Block X)
    {S : Set X} (hs : ∀ᵐ x ∂μ, x ∈ S)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, L.l x = L.l y → π x = π y → R.read x = R.read y)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : ℕ → Block X, Block.Budget Q c ∧ ∀ᶠ n in atTop, ∀ j < n,
      condEntropy μ (L.alg.comap (T^[j]) ⊔ generatedSigmaAlgebra μ (symbol μ (Q n).meas))
        ((symbolPartition μ R.meas).pulledBack (ht.iterate j)).cells ≤ ε := by
  obtain ⟨δ, hd, he⟩ := approximate_recovery (μ := μ) R.meas hε
  obtain ⟨K, hK, hk, d, hd', hsep'⟩ := separate_test (μ := μ) L R hp hs hsep (half_pos hd)
  obtain ⟨Q, hQ, hq⟩ := h d hd' _ (half_pos hd)
  refine ⟨Q, hQ, ?_⟩
  filter_upwards [hq] with n hn
  intro j hj
  obtain ⟨U, hU, hu, hr⟩ := hn j hj
  have hm : μ.real (K ∩ U)ᶜ < δ := by
    rw [compl_inter]
    exact (measureReal_union_le _ _).trans_lt (by linarith)
  let A := L.alg.comap (T^[j]) ⊔ generatedSigmaAlgebra μ (symbol μ (Q n).meas)
  let _ : MeasurableSpace X := mX
  have hA : A ≤ mX := sup_le
    ((MeasurableSpace.comap_mono L.le).trans (ht.iterate j).measurable.comap_le)
    (generatedSigmaAlgebra_le _)
  have hw : Measurable[A] (fun x => (L.l (T^[j] x), (Q n).read x)) := by
    apply Measurable.prodMk
    · exact measurable_iff_comap_le.mpr (by
        change MeasurableSpace.comap (L.l ∘ T^[j]) L.space ≤ A
        rw [← MeasurableSpace.comap_comp]
        exact le_sup_left)
    · apply measurable_iff_comap_le.mpr
      unfold A
      rw [symbol_alg]
      exact le_sup_right
  have hlist (x : X) (hx : T^[j] x ∈ K ∩ U) :
      ∃ s : Finset R.I, s.card ≤ 1 ∧ ∀ y, T^[j] y ∈ K ∩ U →
        (L.l (T^[j] y), (Q n).read y) = (L.l (T^[j] x), (Q n).read x) →
          R.read (T^[j] y) ∈ s := by
    refine ⟨{R.read (T^[j] x)}, by simp, fun y hy hyx => Finset.mem_singleton.mpr ?_⟩
    obtain ⟨hl, hq'⟩ := Prod.mk.inj hyx
    exact hsep' _ hy.1 _ hx.1 hl (hr y x hy.2 hx.2 hl hq')
  simpa only [Nat.cast_one, Real.log_one, add_zero] using
    he _ (hK.inter hU) hm (ht.iterate j) hA hw le_rfl hlist

/-- The gap for a common next symbol is bounded by the cost of resolving
the transverse coordinate. Invariance suffices. -/
theorem Resolves.entropy_gap {I : Type} [Fintype I] (h : Resolves μ T L π c)
    (ht : MeasurePreserving T μ μ) (P : MeasurePartition μ I)
    (hstep : L.alg ⊔ generatedSigmaAlgebra μ P ≤ L.alg.comap T) (hp : Measurable π)
    {S : Set X} (hs : ∀ᵐ x ∂μ, x ∈ S)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, L.l x = L.l y → π x = π y → F.l x = F.l y) :
    condEntropy μ L.alg P.cells - condEntropy μ F.alg P.cells ≤ c := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨R, hf, hr⟩ := finite_test F P (half_pos hε)
  obtain ⟨Q, ⟨r, hr', hc⟩, hq⟩ :=
    h.recover ht hp R hs
      (fun x hx y hy hl he => hf x y (hsep x hx y hy hl he)) (half_pos hε)
  apply sub_le_iff_le_add.mp
  apply ge_of_tendsto hr'.tendsto_log_div
  filter_upwards [hc, hq, eventually_gt_atTop 0] with n hn hrec hn'
  let U := symbol μ (Q n).meas
  let _ := U.index_nonempty
  have hcard : 0 < (Fintype.card (Q n).I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcost := (condEntropy_le_log_card L.le U).trans (Real.log_le_log hcard hn)
  have hbound := (le_add_of_nonneg_right condEntropy_nonneg).trans
    (recovery_with_remainder L.le ht P (symbolPartition μ R.meas) U hstep n)
  have hsum := Finset.sum_le_sum (s := Finset.range n) fun j hj =>
    hrec j (Finset.mem_range.mp hj)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  rw [le_div_iff₀' (Nat.cast_pos.mpr hn')]
  linarith only [hbound, hsum, hcost, mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) n)]

end LedrappierYoung
