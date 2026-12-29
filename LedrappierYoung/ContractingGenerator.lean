import InvariantGraphs.Partitions
import SmoothDynamics.ConditionalTower
import SmoothDynamics.FastLeaves
import SmoothDynamics.Subordinate
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Generation from backward asymptotic pairs

For a prescribed accuracy, most centres see more than half of their
conditional law track them backwards at all sufficiently late times.
Two such centres with the same label share a tracking point. Pulling
these large sets back by the selected times and summing the exceptional
probabilities gives separation by future names on a single conull set.
-/

open MeasureTheory ProbabilityTheory MeasurableSpace Filter Set InvariantGraphs
open SmoothDynamics.ConditionalTower SmoothDynamics.ConditionalPlaques
open SmoothDynamics.FastLeaves SmoothDynamics.Subordinate
open scoped Topology ENNReal

namespace LedrappierYoung

private theorem small_decreasing_tail {X : Type} [MeasurableSpace X]
    {ν : Measure X} [IsProbabilityMeasure ν] {D : ℕ → Set X}
    (hm : ∀ n, MeasurableSet (D n)) (hd : Antitone D)
    (ha : ∀ᵐ x ∂ν, ∃ n, x ∉ D n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n, ν.real (D n) < δ := by
  have hz : ν (⋂ n, D n) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [ha] with x hx h
    obtain ⟨n, hn⟩ := hx
    exact hn (mem_iInter.mp h n)
  have ht := tendsto_measure_iInter_atTop (μ := ν)
    (fun n => (hm n).nullMeasurableSet) hd ⟨0, measure_ne_top _ _⟩
  rw [hz] at ht
  have hr := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  rw [ENNReal.toReal_zero] at hr
  exact (hr.eventually (gt_mem_nhds hδ)).exists

variable {X : Type} [MetricSpace X] [mX : MeasurableSpace X] [CompactSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ X} {L : Label X} {W : Set X}

/-- At one selected time, the label separates distant points outside
a set of arbitrarily small measure. -/
private theorem separates_at_scale (ht : MeasurePreserving T μ μ) (hi : Measurable T.symm)
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂L.law μ x,
      Tendsto (fun n : ℕ => dist (T.symm^[n] x) (T.symm^[n] y)) atTop (𝓝 0))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ (n : ℕ) (S : Set X), μ.real S < δ ∧ ∀ x ∉ S, ∀ y ∉ S,
      L.l (T^[n] x) = L.l (T^[n] y) → dist x y < ε + ε := by
  let E (n : ℕ) := {p : X × X | ∃ j ≥ n, ε ≤ dist (T.symm^[j] p.1) (T.symm^[j] p.2)}
  have hm (n) : MeasurableSet (E n) := by
    have he : E n = ⋃ j : ℕ, ⋃ _ : n ≤ j,
        {p : X × X | ε ≤ dist (T.symm^[j] p.1) (T.symm^[j] p.2)} := by
      ext p
      simp [E]
    rw [he]
    exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
      measurableSet_le measurable_const
        (((hi.iterate j).comp measurable_fst).dist ((hi.iterate j).comp measurable_snd))
  let D (x : X) (n : ℕ) := Prod.mk x ⁻¹' E n
  have hd (x : X) : Antitone (D x) := by
    intro n m hnm y hy
    obtain ⟨j, hj, he⟩ := hy
    exact ⟨j, hnm.trans hj, he⟩
  let B (n : ℕ) := {x | 1 / 2 ≤ (L.law μ x).real (D x n)}
  have hB (n) : MeasurableSet (B n) := by
    let κ := (condExpKernel μ L.alg).comap id (measurable_id'' L.le)
    have hk : Measurable fun x => (L.law μ x).real (D x n) :=
      (Kernel.measurable_kernel_prodMk_left (κ := κ) (hm n)).ennreal_toReal
    exact measurableSet_le measurable_const hk
  have hb : Antitone B := by
    intro n m hnm x hx
    let : IsProbabilityMeasure (L.law μ x) := by unfold Label.law; infer_instance
    exact le_trans hx (measureReal_mono (hd x hnm))
  have ha : ∀ᵐ x ∂μ, ∃ n, x ∉ B n := by
    filter_upwards [h] with x hx
    let : IsProbabilityMeasure (L.law μ x) := by unfold Label.law; infer_instance
    have he : ∀ᵐ y ∂L.law μ x, ∃ n, y ∉ D x n := by
      filter_upwards [hx] with y hy
      obtain ⟨n, hn⟩ := eventually_atTop.mp (hy.eventually (gt_mem_nhds hε))
      refine ⟨n, ?_⟩
      rintro ⟨j, hj, he⟩
      exact (hn j hj).not_ge he
    obtain ⟨n, hn⟩ := small_decreasing_tail (D := D x)
      (fun n => measurable_prodMk_left (hm n)) (hd x) he (by norm_num : (0 : ℝ) < 1 / 2)
    exact ⟨n, hn.not_ge⟩
  obtain ⟨n, hn⟩ := small_decreasing_tail hB hb ha hδ
  refine ⟨n, T^[n] ⁻¹' B n, ?_, ?_⟩
  · rwa [(ht.iterate n).measureReal_preimage (hB n).nullMeasurableSet]
  intro x hx y hy he
  let : IsProbabilityMeasure (L.law μ (T^[n] x)) := by unfold Label.law; infer_instance
  have hx' : (L.law μ (T^[n] x)).real (D (T^[n] x) n) < 1 / 2 := lt_of_not_ge hx
  have hy' : (L.law μ (T^[n] y)).real (D (T^[n] y) n) < 1 / 2 := lt_of_not_ge hy
  rw [← L.constant μ _ _ he] at hy'
  by_contra hxy
  have hleft : Function.LeftInverse T.symm T := T.symm_apply_apply
  have hu : univ ⊆ D (T^[n] x) n ∪ D (T^[n] y) n := by
    intro z _
    rcases le_or_gt ε (dist x (T.symm^[n] z)) with h₁ | h₁
    · left
      refine ⟨n, le_rfl, ?_⟩
      change ε ≤ dist (T.symm^[n] (T^[n] x)) (T.symm^[n] z)
      rwa [hleft.iterate n x]
    · right
      refine ⟨n, le_rfl, ?_⟩
      change ε ≤ dist (T.symm^[n] (T^[n] y)) (T.symm^[n] z)
      rw [hleft.iterate n y, dist_comm]
      exact le_of_not_gt fun h₂ => hxy ((dist_triangle _ _ _).trans_lt (add_lt_add h₁ h₂))
  have hle := (measureReal_mono (μ := L.law μ (T^[n] x)) hu).trans (measureReal_union_le _ _)
  rw [probReal_univ] at hle
  linarith only [hle, hx', hy']

/-- The forward label itinerary separates a conull set. The rates and
onset times of backward convergence may depend on the pair of points. -/
theorem separates_of_backward_asymptotic (ht : MeasurePreserving T μ μ)
    (hi : Measurable T.symm) (hw : ∀ᵐ x ∂μ, x ∈ W)
    (h : ∀ᵐ x ∂μ, ∀ y ∈ W, L.l x = L.l y →
      Tendsto (fun n : ℕ => dist (T.symm^[n] x) (T.symm^[n] y)) atTop (𝓝 0)) :
    ∃ Y : Set X, MeasurableSet Y ∧ (∀ᵐ x ∂μ, x ∈ Y) ∧
      InjOn (fun x (n : ℕ) => L.l (T^[n] x)) Y := by
  have hp : ∀ᵐ x ∂μ, ∀ᵐ y ∂L.law μ x,
      Tendsto (fun n : ℕ => dist (T.symm^[n] x) (T.symm^[n] y)) atTop (𝓝 0) := by
    filter_upwards [h, ae_ae_condExpKernel L.le hw, ae_same_label (μ := μ) L.meas]
      with x hx hfull hsame
    filter_upwards [hfull, hsame] with y hy he
    exact hx y hy he.symm
  choose N S hS hdist using fun k : ℕ =>
    separates_at_scale (L := L) ht hi hp
      (by positivity : 0 < 1 / ((k : ℝ) + 1)) (by positivity : 0 < 1 / ((k : ℝ) + 1)^2)
  have hs : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1)^2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  have hsum : (∑' n, μ (S n)) ≠ ∞ := by
    refine ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (tsum_le_tsum fun n => ?_)
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (S n))]
    exact ENNReal.ofReal_le_ofReal (hS n).le
  obtain ⟨A, hA, hm, hz⟩ := exists_measurable_superset_of_null
    (ae_iff.mp (ae_eventually_notMem hsum))
  have hgood (x : X) (hx : x ∈ Aᶜ) : ∀ᶠ n in atTop, x ∉ S n :=
    of_not_not fun h' => hx (hA h')
  refine ⟨Aᶜ, hm.compl, measure_eq_zero_iff_ae_notMem.mp hz, ?_⟩
  intro x hx y hy he
  apply dist_le_zero.mp
  have hr := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have ht' := hr.add hr
  rw [zero_add] at ht'
  apply ge_of_tendsto ht'
  filter_upwards [hgood x hx, hgood y hy] with k hx' hy'
  exact (hdist k x hx' y hy' (congrFun he (N k))).le

/-- Generation needs neither ergodicity nor monotonicity of the label. -/
theorem generating_of_backward_asymptotic (ht : MeasurePreserving T μ μ)
    (hi : Measurable T.symm) (hw : ∀ᵐ x ∂μ, x ∈ W)
    (h : ∀ᵐ x ∂μ, ∀ y ∈ W, L.l x = L.l y →
      Tendsto (fun n : ℕ => dist (T.symm^[n] x) (T.symm^[n] y)) atTop (𝓝 0)) :
    mX ≤ eventuallyMeasurableSpace (⨆ n : ℕ, L.alg.comap (T^[n])) (ae μ) := by
  obtain ⟨Y, hm, hY, he⟩ := separates_of_backward_asymptotic (L := L) ht hi hw h
  exact generating_of_injOn ht.measurable L.meas hm hY he

/-- In particular any positive-rate fast label generates, even when
its fibres have no common bound on the backward contraction prefactor. -/
theorem generating_of_fast_fibres (ht : MeasurePreserving T μ μ)
    (hi : Measurable T.symm) (hw : ∀ᵐ x ∂μ, x ∈ W)
    (h : ∀ᵐ x ∂μ, ∀ y ∈ W, L.l x = L.l y → ∃ b : ℝ, 0 < b ∧ y ∈ leaf T b x) :
    mX ≤ eventuallyMeasurableSpace (⨆ n : ℕ, L.alg.comap (T^[n])) (ae μ) := by
  apply generating_of_backward_asymptotic (L := L) ht hi hw
  filter_upwards [h] with x hx y hy he
  obtain ⟨b, hb, hxy⟩ := hx y hy he
  exact dist_tendsto_zero hxy hb.le

end LedrappierYoung
