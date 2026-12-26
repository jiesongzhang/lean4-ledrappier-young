import LedrappierYoung.NeutralDisks

/-!
# Ledrappier–Young entropy and conditional dimensions for arbitrary spectra

Both directions use the metric disk formulation. In the mixed case the
same observation gives local interiors and the entire entropy formula.
-/

noncomputable section

open MeasureTheory ErgodicTheory ErgodicTheory.Entropy Bundle Manifold Set Filter
open InvariantGraphs InvariantGraphs.LedrappierYoung
open SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open scoped Matrix.Norms.L2Operator Topology

namespace LedrappierYoung

open Recurrent Metric

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," X ")" => (fun x : X => TangentSpace I(d) x)

section
variable {d k : ℕ} {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [ChartedSpace V(d) X] [IsManifold I(d) 1 X] [RiemannianBundle TX(d,X)]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X}
    {a : Choice d X} {O : X → Set X} {B : ℝ} {U : Set X} {lam : Fin k → ℝ}
    {E : Fin k → X → Submodule ℝ V(d)} {rank : Finset (Fin k) → ℕ}

/-- Combine weighted disk estimates and the entropy endpoint on one tower. -/
theorem RegularSplitting.neutral_manifold
    (R : RegularSplitting μ T (gen a T) U k lam E rank)
    (P : MetricPatches a O B) (ht : Ergodic T μ)
    (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    {α : ℝ} (hg : ChartHolder d T.symm α)
    (hp : ∃ i, 0 < lam i) (i₀ : Fin k) (hz : lam i₀ = 0) :
    ∃ q L δ, UnstableFlag μ T U lam (fun x i => tangentBand a x (E i x)) q L δ := by
  obtain ⟨D, p, g, L₀, M, u, hP, hF, hu, hball⟩ := Atlas.manifold_atlas P hi hg
  obtain ⟨K, hK⟩ := generator_bound a hf hi
  rw [← inverse_generator a hf hi] at hF
  obtain ⟨L, N, m, emb, J, J', hL, hN, hπ, hj, hk, P', F'⟩ :=
    R.ambient_data hf.continuous hi.continuous hK hP hF hu hball
  have hb (x : X) (_ : x ∈ U) : closedBall x (min u 1) ⊆ D x :=
    (closedBall_subset_closedBall (min_le_left _ _)).trans (hball x)
  obtain ⟨q, τ, χ, t, idx, H, _⟩ := positive_cuts R.strict hp (Real.log (max 1 (L:ℝ)))
  obtain ⟨w, V, Y, A', δ, hw, hbr, hV, hW, hδ, hr, hd⟩ :=
    R.neutral_disk_tower ht (le_max_left _ _) hk P' F' (lt_min hu zero_lt_one)
      (min_le_right _ _) hb hL hN hπ hj H i₀ hz
  have G := R.observed_of_tower ht H hw hbr hV hW hδ hr
  refine ⟨q, A', δ, G.positive, G.length, G.zero, G.nested, G.observations, G.endpoint,
    ?_, G.exact, ?_, G.step, G.total, G.ruelle⟩
  · refine ⟨Y, hW.measurable, hW.full, hW.subset.trans hV, hW.invariant, ?_⟩
    intro j hj'
    obtain ⟨b, hb₀, hb', h⟩ := hd j hj'
    refine ⟨b, hb₀, hb', fun v hv hv' => ?_⟩
    filter_upwards [R.full, (h v hv hv').2] with x hx hx'
    rw [R.tangent_rank x hx (Finset.Iic j)]
    exact hx'
  · intro j hj'
    obtain ⟨b, hb₀, hb', h⟩ := hd j hj'
    obtain ⟨r, hr, hr'⟩ := exists_between hb'
    have hA : FastPartition μ T.toEquiv (lam j) (A' (j.val+1)) :=
      ⟨Y, r, hW.full, hb₀.trans hr, hr', (h r hr hr').1,
        fun v hv hv' => contractsOnAtom_of_disk (h v (hr.trans hv) hv').2⟩
    exact ⟨hA, fun _ hQ => hA.exact hQ hi.continuous
      (G.exact.mono fun _ hx => hx _ (Nat.succ_pos j.val) ((G.positive j).mp hj'))⟩

variable [IsContinuousRiemannianBundle V(d) TX(d,X)] [IsRiemannianManifold I(d) X]

/-- The full metric flag, including centre directions and empty flags. -/
theorem general_formula (ht : Ergodic T μ)
    (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    {α : ℝ} (hh : ChartHolder d T α) : EntropyDimensionFormula d μ T := by
  obtain ⟨a, O, B, P⟩ := choose_metric_patches (d := d) (X := X)
  obtain ⟨k, lam, E, rank, U, R⟩ := derivative_splitting a ht hf hi
  have S := R.tangent_spectrum hf hi
  have hg := hh.inverse hf hi
  by_cases hp : ∃ i, 0 < lam i
  · by_cases hn : ∀ i, lam i ≠ 0
    · obtain ⟨_, _, H⟩ := R.manifold_disks P ht hf hi hg hp hn
      obtain ⟨q, L, δ, H'⟩ := R.tangent_flag hi.continuous H
      exact ⟨k, lam, U, _, q, L, δ, S, H'⟩
    obtain ⟨i, hz⟩ : ∃ i, lam i = 0 := by
      by_contra h
      exact hn (fun i hi => h ⟨i, hi⟩)
    obtain ⟨q, L, δ, H⟩ := R.neutral_manifold P ht hf hi hg hp i hz
    exact ⟨k, lam, U, _, q, L, δ, S, H⟩
  have hz := R.nonpositive_entropy P ht hf hi hh (fun i => le_of_not_gt (fun h => hp ⟨i, h⟩))
  obtain ⟨q, H⟩ := R.zero_flag P ht hf hi hg hz
  exact ⟨k, lam, U, _, q, _, _, S, H⟩

/-- The two flags give the same total entropy. -/
theorem general_both (ht : Ergodic T μ)
    (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    {α : ℝ} (hh : ChartHolder d T α) :
    TwoSidedFormula d μ T :=
  ⟨general_formula ht hf hi hh,
    general_formula (T := T.symm) (Ergodic.symm (e := T) ht) hi hf (hh.inverse hf hi),
    ksEntropy_symm (T := T) ht.toMeasurePreserving⟩

/-- All dimensions and all spectra, for a map with locally Hölder derivative. -/
theorem ledrappier_young_general (f : Diffeomorph I(d) I(d) X X 1)
    (ht : Ergodic f μ) {α : ℝ} (hh : ChartHolder d f α) :
    TwoSidedFormula d μ f.toHomeomorph.toMeasurableEquiv :=
  general_both (T := f.toHomeomorph.toMeasurableEquiv) ht
    f.contMDiff f.symm.contMDiff hh

end

variable {d : ℕ} {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [ChartedSpace V(d) X] [IsManifold I(d) 2 X] [RiemannianBundle TX(d,X)]
    [IsContinuousRiemannianBundle V(d) TX(d,X)] [IsRiemannianManifold I(d) X]
    {μ : Measure X} [IsProbabilityMeasure μ]

/-- C² case. There are no additional assumptions on entropy or exponents. -/
theorem ledrappier_young_general_C2 (f : Diffeomorph I(d) I(d) X X 2)
    (ht : Ergodic f μ) :
    TwoSidedFormula d μ f.toHomeomorph.toMeasurableEquiv :=
  general_both (T := f.toHomeomorph.toMeasurableEquiv) ht
    (f.contMDiff.of_le one_le_two) (f.symm.contMDiff.of_le one_le_two)
    (ChartHolder.of_contMDiff f.contMDiff)

end LedrappierYoung
