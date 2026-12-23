import LedrappierYoung.Cuts
import LedrappierYoung.FullWord

/-!
# Partial dimensions for finite towers of observations

A cut fixes the entire future of one factor, in addition to the full past.
At that cut the conditional entropy is the total entropy minus the entropy
of the factor. The relative mixed-word theorem subtracts exactly the same
contribution on the probability side. Only metric inclusions are used to
pass to local and Hausdorff dimensions.
-/

open MeasureTheory Filter Set ErgodicTheory.Entropy
open SmoothDynamics.Subordinate SmoothDynamics.GrowthTransport
open SmoothDynamics.ConditionalPlaques SmoothDynamics.TwoSpeed
open InvariantGraphs.PartitionBridge InvariantGraphs.LedrappierYoung
open scoped Topology

namespace LedrappierYoung.Flag
noncomputable section
variable {I X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace I] [Fintype I] [StandardBorelSpace I]
    (F : Flag I) {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ X} {p : X → I}

/-- Logarithmic mass rate on each faster plaque. No geometric assumption. -/
theorem cut_rate (ht : Ergodic T μ) (hi : Measurable T.symm)
    (hp : Measurable p) {i m : ℕ} (him : i ≤ m) :
    ∀ᵐ x ∂μ, HasRate (fun n =>
      ((F.tail i).mixed ht.measurable hp (m-i) n).mass (fast T p (F.symbol i)) μ x)
      (-(F.χ 0 * (F.dimension ht.measurable hp μ m - F.dimension ht.measurable hp μ i))) := by
  have h := conditional_word_rate ht hi hp (F.measurable i)
    ((F.tail i).first_le_mixed ht.measurable hp (m-i))
    ((F.tail i).mixed_le_full ht.measurable hp (m-i))
    ((F.tail i).mixed_rate ht hi hp (m-i))
  rw [tail_dimension, Nat.add_sub_of_le him] at h
  change ∀ᵐ x ∂μ, HasRate _ (-(F.χ 0 * (F.entropy ht.measurable hp μ i / F.χ 0 + _) -
    F.entropy ht.measurable hp μ i)) at h
  rw [mul_add, mul_div_cancel₀ _ F.pos.ne', add_sub_cancel_left] at h
  exact h

variable [MetricSpace X] [BorelSpace X] [SecondCountableTopology X]

omit [BorelSpace X] [SecondCountableTopology X] [StandardBorelSpace X] in
/-- The same radii work at every cut. -/
theorem fits_cut (ht : Measurable T) (hp : Measurable p) {i m : ℕ} (him : i ≤ m)
    {x : X} (hf : Fits (past T p) x (fun n => (F.mixed ht hp m n).cell x) (F.χ 0)) :
    Fits (fast T p (F.symbol i)) x
      (fun n => ((F.tail i).mixed ht hp (m-i) n).cell x) (F.χ 0) := by
  obtain ⟨r, s, hr, hs, hb⟩ := hf
  refine ⟨r, s, hr, hs, ?_⟩
  filter_upwards [hb] with n hn
  have he {y : X} (e : fast T p (F.symbol i) y = fast T p (F.symbol i) x) :=
    F.tail_cell ht hp i (m-i) n e
  simp only [Nat.add_sub_of_le him] at he
  refine ⟨hn.1, ?_, ?_⟩
  · rintro y ⟨hy, e⟩
    exact (he e).mpr (hn.2.1 ⟨hy, congrArg Prod.fst e⟩)
  · rintro y ⟨hy, e⟩
    exact hn.2.2 ⟨(he e).mp hy, congrArg Prod.fst e⟩

theorem cut_exact (ht : Ergodic T μ) (hi : Measurable T.symm)
    (hp : Measurable p) {i m : ℕ} (him : i ≤ m)
    (hf : ∀ᵐ x ∂μ, Fits (fast T p (F.symbol i)) x
      (fun n => ((F.tail i).mixed ht.measurable hp (m-i) n).cell x) (F.χ 0)) :
    ∀ᵐ x ∂μ, Exact ((F.cut ht.measurable hp hi i).law μ x)
      (F.dimension ht.measurable hp μ m - F.dimension ht.measurable hp μ i) := by
  have ha := measurable_fast ht.measurable hi hp (F.measurable i)
  have h := SmoothDynamicsErgodic.dimension_of_fits ha F.pos hf
    (F.cut_rate ht hi hp him)
  rw [mul_div_cancel_left₀ _ F.pos.ne'] at h
  exact SmoothDynamicsErgodic.exact_on_plaques ha h

/-- The entropy and dimension of the full past and of every cut, on a single
conull set. The slowest direction has index zero. Passing from cut i to cut
i+1 fixes more of the future and removes one direction. -/
theorem formula (ht : Ergodic T μ) (hi : Measurable T.symm) (hp : Measurable p)
    (m : ℕ) (hlast : F.symbol m = id)
    (hfull : ∀ᵐ x ∂μ, Fits (past T p) x
      (fun n => (F.mixed ht.measurable hp m n).cell x) (F.χ 0)) :
    let H := F.entropy ht.measurable hp μ
    let D := F.dimension ht.measurable hp μ
    let L := F.cut ht.measurable hp hi
    let δ := fun i => D m - D i
    let h := fun i => H m - H i
    (H m : EReal) = ksEntropy μ T ∧
    InvariantGraphs.ObservationData μ T (pastLabel T hi hp) (H m) ∧
    (∀ i, i ≤ m → InvariantGraphs.ObservationData μ T (L i) (h i)) ∧
    h m = 0 ∧ δ m = 0 ∧ 0 ≤ D m - δ 0 ∧
    H m - h 0 = F.χ 0 * (D m - δ 0) ∧
    (∀ i, i < m → (L i).alg ≤ (L (i+1)).alg ∧ 0 ≤ δ i - δ (i+1) ∧
      h i - h (i+1) = F.χ (i+1) * (δ i - δ (i+1))) ∧
    ksEntropy μ T = ((F.χ 0 * (D m - δ 0) +
      ∑ i ∈ Finset.range m, F.χ (i+1) * (δ i - δ (i+1)) : ℝ) : EReal) ∧
    ∀ᵐ x ∂μ, Exact (law μ (past T p) x) (D m) ∧
      ∀ i, i ≤ m → Exact ((L i).law μ x) (δ i) := by
  let H := F.entropy ht.measurable hp μ
  let D := F.dimension ht.measurable hp μ
  let δ i := D m - D i
  have hm : H m = pastEntropy μ ht.measurable hp := by
    unfold H entropy
    simp [hlast]
  obtain ⟨s, hs, hsm, hgood⟩ := hfull.exists_measurable_mem
  have hgen : InjOn (fun x (n : ℕ) => past T p (T^[n] x)) s := by
    intro x hx y _ he
    obtain ⟨r, R, _, hR, hb⟩ := hgood x hx
    have hey : past T p y = past T p x := (congrFun he 0).symm
    apply dist_le_zero.mp
    rw [dist_comm]
    apply ge_of_tendsto (hR.tendsto_zero (neg_lt_zero.mpr F.pos))
    filter_upwards [hb] with n hn
    have hw := (shifted_past_iff ht.measurable hp n hey).mp (congrFun he n).symm
    exact (Metric.mem_ball.mp (hn.2.2 ⟨F.mixed_le_full ht.measurable hp m n hw, hey⟩)).le
  have hobs := past_observation ht.measurable hi hp hsm hs hgen
  have hks : (H m : EReal) = ksEntropy μ T := by
    rw [hm]
    exact (InvariantGraphs.Terminal.terminal_observation ht.toMeasurePreserving hi hp hobs).1
  have hn : 0 ≤ H 0 := InvariantGraphs.PartialEntropy.oneStep_nonneg
    (past_step ht.measurable hi ((F.measurable 0).comp hp))
  have h0 : D m - δ 0 = H 0 / F.χ 0 := by
    simp [δ, D, dimension, H]
  have step (i : ℕ) : δ i - δ (i+1) = (H (i+1) - H i) / F.χ (i+1) := by
    unfold δ D H
    rw [F.dimension_step ht.measurable hp μ i]
    ring
  have sum (i : ℕ) : F.χ (i+1) * (δ i - δ (i+1)) = H (i+1) - H i := by
    rw [step, mul_div_cancel₀ _ (F.positive _).ne']
  have s0 : F.χ 0 * (D m - δ 0) = H 0 := by
    rw [h0, mul_div_cancel₀ _ F.pos.ne']
  refine ⟨hks, ?_, ?_, sub_self _, sub_self _, ?_, ?_, ?_, ?_, ?_⟩
  · change InvariantGraphs.ObservationData μ T _ (H m)
    rwa [hm]
  · intro i _
    change InvariantGraphs.ObservationData μ T _ (H m - H i)
    rw [hm]
    exact F.cut_observation hp ht.toMeasurePreserving hi hsm hs hgen i
  · change 0 ≤ D m - δ 0
    rw [h0]
    exact div_nonneg hn F.pos.le
  · exact (sub_sub_cancel (H m) (H 0)).trans s0.symm
  · intro i _
    refine ⟨F.nested ht.measurable hp hi i, ?_, ?_⟩
    · change 0 ≤ δ i - δ (i+1)
      rw [step]
      exact div_nonneg (sub_nonneg.mpr (F.entropy_mono ht hi hp (Nat.le_succ i)))
        (F.positive _).le
    · exact (show H m - H i - (H m - H (i+1)) = H (i+1) - H i by ring).trans (sum i).symm
  · rw [← hks]
    apply congrArg (fun t : ℝ => (t : EReal))
    change H m = F.χ 0 * (D m - δ 0) + ∑ i ∈ Finset.range m, F.χ (i+1) * (δ i - δ (i+1))
    simp_rw [s0, sum, Finset.sum_range_sub, add_sub_cancel]
  · exact (F.exact ht hi hp m hfull).and (ae_all_iff.mpr fun i =>
      ae_all_iff.mpr fun him => F.cut_exact ht hi hp him
        (hfull.mono fun _ hx => F.fits_cut ht.measurable hp him hx))

end
end LedrappierYoung.Flag
