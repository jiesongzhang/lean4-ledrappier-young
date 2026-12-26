import LedrappierYoung.NeutralGrid
import LedrappierYoung.NeutralTower

/-!
# Recovering full entropy with precision-dependent observations

Keep the fast label and its partial entropy fixed. For each coding slope
adjoin a fresh grid at the scale of the new neutral chart. This product
still has bounded branching, and equality of its past and the chart value
recovers the original fast label on a conull set.
-/

open MeasureTheory Set Filter InvariantGraphs InvariantGraphs.LedrappierYoung
open InvariantGraphs.PartitionBridge SmoothDynamics.Subordinate SmoothDynamics.FastLeaves
open ErgodicTheory.Entropy
open scoped NNReal

namespace LedrappierYoung

theorem BoundedBranches.pair {X I J : Type} {T : X ≃ X} {a : X → I} {b : X → J}
    (ha : BoundedBranches T a) (hb : BoundedBranches T b) :
    BoundedBranches T (fun x => (a x, b x)) := by
  obtain ⟨n, hn⟩ := ha
  obtain ⟨m, hm⟩ := hb
  refine ⟨n * m, fun i => ?_⟩
  obtain ⟨S, hS, hs⟩ := hn i.1
  obtain ⟨J', hJ, hj⟩ := hm i.2
  refine ⟨S ×ˢ J', by rw [Finset.card_product]; exact Nat.mul_le_mul hS hJ, ?_⟩
  intro x hx
  exact Finset.mem_product.mpr ⟨hs x (congrArg Prod.fst hx), hj x (congrArg Prod.snd hx)⟩

namespace Recurrent

variable {X I : Type} [MetricSpace X] [MeasurableSpace X] [CompactSpace X] [BorelSpace X]
    [MeasurableSpace I] [StandardBorelSpace I] [Countable I]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ X} {a : X → I}
    {t s : ℝ} {m : ℕ} {E : Set X} {F : Label X}

/-- The last positive level need only agree almost surely with the
intersection of a past and the fast relation. Neither the grid nor its
regular set needs to work at any other precision. -/
theorem Codes.full_entropy_of_bands (H : Codes T a t E F)
    (ht : Ergodic T μ) (hi : Ergodic T.symm μ) (ha : Measurable a)
    (hbr : BoundedBranches T a) (he : ∀ᵐ x ∂μ, x ∈ E)
    {h : ℝ} (ho : ObservationData μ T F h)
    (ht₀ : 0 < t) (hs : t < s)
    {n : ℕ} {e : X → Fin n → ℝ} {K J L : ℝ≥0}
    (hT : LipschitzWith L T) (hπ : LipschitzWith K e) (hj : AntilipschitzWith J e)
    (hgeom : ∀ p : ℝ, 0 < p → ∃ ε τ : ℝ, 0 < ε ∧ 3 * ε < p ∧ 2 * ε < s ∧ τ < 0 ∧
      LocalControl μ T m τ (-ε) ε s 1) :
    (h : EReal) = ksEntropy μ T := by
  apply full_entropy_of_variable_windows (m := m) ht hi.measurable ho
  intro p hp
  obtain ⟨ε, τ, hε, hsmall, hfast, hτ, hlocal⟩ := hgeom (min p t) (lt_min hp ht₀)
  obtain ⟨hp', ht'⟩ := lt_min_iff.mp hsmall
  obtain ⟨w, U, hw, hbw, hU, hu, _, π, c, hm, hb, hc, hc₁, hctrl⟩ :=
    hlocal.neutral_grid ht hi.measurable hτ hT hπ hj
  let b := fun x => (a x, w x)
  have hm' : Measurable b := ha.prodMk hw
  obtain ⟨B, _, _, V, hv, hv', hr⟩ := (hbr.pair hbw).finite_past ht.measurable hi hm'
  let P := pastLabel T hi.measurable hm'
  have back (x y : X) (hxy : P.l (T x) = P.l (T y)) : P.l x = P.l y := by
    change past T b (T x) = past T b (T y) at hxy
    change past T b x = past T b y
    funext j
    simpa only [past_succ] using congrFun hxy (j+1)
  have right (x y : X) (hxy : P.l x = P.l y) : past T w x = past T w y := by
    change past T b x = past T b y at hxy
    exact funext fun j => congrArg Prod.snd (congrFun hxy j)
  refine ⟨P, B, V, hv, hv', fun x hx y _ => hr x hx y, ?_⟩
  apply window_of_neutral_band (L := P) (U := U ∩ E) back hε hp' hfast hm hb (hu.and he)
  · intro x hx y hy hxy hπxy
    apply (H.on_core _ hx.2 _ hy.2).mpr
    have hpast : past T b x = past T b y := hxy
    refine ⟨funext fun j => congrArg Prod.fst (congrFun hpast j), ?_⟩
    exact ((hctrl x hx.1 y hy.1 (right x y hxy)).zero_iff (hc₁ x) dist_nonneg
      (by linarith only [hε, ht']) hs).mp (dist_eq_zero.mpr hπxy)
  · intro β hβ
    obtain ⟨K', C, hk, hk', hC, hbound⟩ := bounded_piece (μ := μ) hc hβ
    have heq : (K' ∩ U)ᶜ =ᵐ[μ] K'ᶜ := hu.mono fun x hx => by simp [hx]
    refine ⟨K' ∩ U, C, hk.inter hU, (measureReal_congr heq).trans_lt hk', hC, ?_⟩
    intro x hx y hy hxy
    exact (hctrl x hx.2 y hy.2 (right x y hxy)).weaken (hc₁ x) dist_nonneg
      (hbound x hx.1) le_rfl le_rfl

/-- Finish all positive levels of the given flag, using the neutral
charts only for the last entropy identification. -/
theorem BackwardFlag.formula_with_bands {q : ℕ} {τ χ : ℕ → ℝ} {r : ℕ → ℕ} {U : Set X}
    (G : BackwardFlag μ T a U q τ χ r) (ht : Ergodic T μ) (hi : Continuous T.symm)
    (ha : Measurable a) (hbr : BoundedBranches T a) (hq : 1 ≤ q)
    (ht₀ : 0 < τ q) (hs : τ q < s)
    {n : ℕ} {e : X → Fin n → ℝ} {K J L₀ : ℝ≥0}
    (hT : LipschitzWith L₀ T) (hπ : LipschitzWith K e) (hj : AntilipschitzWith J e)
    (hgeom : ∀ p : ℝ, 0 < p → ∃ ε t : ℝ, 0 < ε ∧ 3 * ε < p ∧ 2 * ε < s ∧ t < 0 ∧
      LocalControl μ T m t (-ε) ε s 1) :
    ∃ W L, Tower μ T a U q τ χ W L ∧ ∃ δ, FlagFormula μ T L q χ δ ∧
      ∀ i, i < q → δ (i+1) - δ i ≤ (r (i+1) : ℝ) := by
  obtain ⟨W, L, H⟩ := G.data.exists_tower ht hi ha
  refine ⟨W, L, H, ?_⟩
  let f : X ≃ᵐ X := ⟨T, ht.measurable, hi.measurable⟩
  have hi' : Ergodic T.symm μ := Ergodic.symm (e := f) ht
  have hmesh := HasMesh.of_bilipschitz hπ hj (isCompact_range hπ.continuous).isBounded
  obtain ⟨P, hp⟩ := H.common ht.measurable ha hbr
  have ho : ObservationData μ T (L q) (PartialEntropy.value (L q).alg μ T) := by
    obtain ⟨V, hV, hv, hinj⟩ := H.generates ht q hq le_rfl
    refine ⟨?_, generating_of_injOn ht.measurable (L q).meas hV hv hinj, ?_⟩
    · rw [(hp q le_rfl).refinement ht.measurable]
      exact le_sup_right
    · rw [(hp q le_rfl).entropy ht.measurable]
      exact (hp q le_rfl).oneStep ht.measurable
  have hend := (H.codes q hq le_rfl).full_entropy_of_bands ht hi' ha hbr H.full ho
    ht₀ hs hT hπ hj hgeom
  exact complete_flag_of_windows ht hq H.zero hend (H.generates ht) H.nested hp
    (fun _ hi => H.positive _ (Nat.succ_pos _) hi)
    (fun _ hi => (H.shrinks ht _ (Nat.succ_pos _) hi).onPieces) (H.windows ht G.mixed hp) hmesh

end Recurrent
end LedrappierYoung
