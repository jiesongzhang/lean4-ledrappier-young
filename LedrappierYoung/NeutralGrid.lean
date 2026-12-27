import LedrappierYoung.NeutralTower
import LedrappierYoung.CommonBand

/-!
# Recovering the terminal entropy with varying auxiliary pasts

The final fast partition is fixed. At each coding slope we enlarge its
original observation by an auxiliary grid that fits the neutral chart
for that slope. Both observations have bounded branching. Equality of
the enlarged past together with equality of the neutral coordinate
recovers the fixed fast label. The auxiliary grid need not work for
any other slope.
-/

open MeasureTheory Set Filter InvariantGraphs InvariantGraphs.LedrappierYoung
open InvariantGraphs.PartitionBridge SmoothDynamics.Subordinate SmoothDynamics.FastLeaves
open ErgodicTheory.Entropy
open scoped Topology

namespace LedrappierYoung

theorem BoundedBranches.pair {X I J : Type} {T : X ≃ X} {a : X → I} {b : X → J}
    (ha : BoundedBranches T a) (hb : BoundedBranches T b) :
    BoundedBranches T (fun x => (a x, b x)) := by
  obtain ⟨M, hM⟩ := ha
  obtain ⟨N, hN⟩ := hb
  refine ⟨M * N, fun i => ?_⟩
  obtain ⟨A, hA, h₁⟩ := hM i.1
  obtain ⟨B, hB, h₂⟩ := hN i.2
  refine ⟨A ×ˢ B, by rw [Finset.card_product]; exact Nat.mul_le_mul hA hB, fun x hx => ?_⟩
  exact Finset.mem_product.mpr ⟨h₁ x (congrArg Prod.fst hx), h₂ x (congrArg Prod.snd hx)⟩

namespace Recurrent

variable {X I : Type} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ X} {a : X → I} {q m : ℕ} {τ χ : ℕ → ℝ} {U E : Set X}
    {L : ℕ → Label X} {F : Label X} {rank : ℕ → ℕ} {t h : ℝ}

/-- The transverse dimension and fast rate are fixed. The grid and the
conull set of validity may vary with the neutral band. -/
def NeutralGrids (μ : Measure X) (T : X ≃ X) (t : ℝ) (m : ℕ) : Prop :=
  ∃ f > max 0 t, ∀ ε > (0 : ℝ), ε < f →
    ∃ (d : ℕ) (w : X → ℕ × (Fin d → ℤ)) (V : Set X),
      Measurable w ∧ BoundedBranches T w ∧ MeasurableSet V ∧ (∀ᵐ x ∂μ, x ∈ V) ∧
      ControlAt T V (fun x y => past T w x = past T w y) m (-ε) ε f

variable [IsProbabilityMeasure μ] [MeasurableSpace I] [StandardBorelSpace I] [Countable I]

omit [Countable I] in
/-- At a given slope, the window lives over the joint past. Only the
original past is required in the description of the target label. -/
private theorem NeutralGrids.window (H : NeutralGrids μ T t m)
    (hi : Measurable T.symm) (ha : Measurable a) (hbr : BoundedBranches T a)
    (hE : ∀ᵐ x ∂μ, x ∈ E)
    (hF : ∀ x ∈ E, ∀ y ∈ E, past T a x = past T a y → y ∈ leaf T t x → F.l x = F.l y)
    {p : ℝ} (hp : 0 < p) :
    ∃ (d : ℕ) (b : X → I × (ℕ × (Fin d → ℤ))) (hb : Measurable b),
      BoundedBranches T b ∧ Nonempty (WindowChart μ T (pastLabel T hi hb) F m p) := by
  obtain ⟨f, hft, H⟩ := H
  obtain ⟨hf, ht⟩ := max_lt_iff.mp hft
  obtain ⟨ε, hε, he⟩ := exists_between (lt_min (show 0 < p / 3 by positivity)
    (show 0 < f / 2 by positivity))
  obtain ⟨he₁, he₂⟩ := lt_min_iff.mp he
  obtain ⟨d, w, V, hw, hbw, hV, hv, π, C, hm, hb, hC, h₁, hc⟩ :=
    H ε hε (he₂.trans (half_lt_self hf))
  let b := fun x => (a x, w x)
  have hback (x y) (hxy : past T b (T x) = past T b (T y)) :
      past T b x = past T b y := by
    funext n
    simpa only [past_succ] using congrFun hxy (n+1)
  have hgrid (x y) (hxy : past T b x = past T b y) : past T w x = past T w y :=
    funext fun n => congrArg Prod.snd (congrFun hxy n)
  refine ⟨d, b, ha.prodMk hw, hbr.pair hbw,
    window_of_neutral_band (U := E ∩ V) (ε := ε) (f := f) hback hε (by linarith only [he₁])
      (by linarith only [he₂]) hm hb (hE.and hv) ?_ ?_⟩
  · intro x hx y hy hpast hπ
    apply hF x hx.1 y hy.1 (funext fun n => congrArg Prod.fst (congrFun hpast n))
    have h := hc x hx.2 y hy.2 (hgrid x y hpast)
    refine mem_iff_exp_bound.mpr ⟨f, ht, C x, zero_le_one.trans (h₁ x),
      Eventually.of_forall fun n => ?_⟩
    simpa only [hπ, dist_self, mul_zero, zero_add, scale, mul_comm (-f)] using h.upper n
  · intro β hβ
    obtain ⟨K, hK, hk, M, h⟩ := uniform_upper_of_ae_bddAbove (μ := μ)
      (f := fun _ => C) (fun _ => hC.aemeasurable)
      (ae_of_all _ fun x => ⟨C x, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩) hβ
    have heq : (K ∩ V)ᶜ =ᵐ[μ] Kᶜ := hv.mono fun x hx => by simp [hx]
    refine ⟨K ∩ V, max 1 M, hK.inter hV, (measureReal_congr heq).trans_lt hk,
      le_max_left _ _, fun x hx y hy hxy => ?_⟩
    exact (hc x hx.2 y hy.2 (hgrid x y hxy)).weaken (h₁ x) dist_nonneg
      ((h x hx.1 0).trans (le_max_right _ _)) le_rfl le_rfl

variable [CompactSpace X] [BorelSpace X]

/-- A generating increasing label has full entropy if it identifies pairs
in one observed past which approach each other faster than the cutoff.
The auxiliary observations need no nesting or compatibility across slopes. -/
theorem NeutralGrids.endpoint (H : NeutralGrids μ T t m)
    (ht : Ergodic T μ) (ha : Measurable a) (hbr : BoundedBranches T a)
    (ho : ObservationData μ T F h) (hE : ∀ᵐ x ∂μ, x ∈ E)
    (hF : ∀ x ∈ E, ∀ y ∈ E, past T a x = past T a y → y ∈ leaf T t x → F.l x = F.l y) :
    (h : EReal) = ksEntropy μ T := by
  let e : X ≃ᵐ X := ⟨T, ht.measurable, GeometricBound.inverse_measurable ht.measurable⟩
  have hi : Ergodic T.symm μ := Ergodic.symm (e := e) ht
  refine le_antisymm (PartialEntropy.oneStep_le_ksEntropy F.le ho.inc ht.toMeasurePreserving
    ho.step) ?_
  have hlim : Tendsto (fun p : ℝ => ((h + p*m : ℝ) : EReal)) (𝓝[>] 0) (𝓝 (h : EReal)) := by
    have hcont : Continuous (fun p : ℝ => ((h + p*m : ℝ) : EReal)) :=
      EReal.continuous_coe_iff.mpr (by fun_prop)
    simpa using (hcont.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with p hp
  obtain ⟨_, b, hb, hbb, ⟨G⟩⟩ := H.window hi.measurable ha hbr hE hF (show 0 < p from hp)
  obtain ⟨B, _, _, V, hv, hv', hr⟩ := hbb.finite_past ht.measurable hi hb
  exact (G.resolves ht hp).ksEntropy_le ht.toMeasurePreserving hi.measurable ho G.measurable
    G.full G.separates B hv hv' (fun x hx y _ => hr x hx y)

/-- Complete the recurrent flag without a uniform neutral chart over
the observed past. -/
theorem Tower.formula_of_neutral_grids (H : Tower μ T a U q τ χ E L)
    (ht : Ergodic T μ) (ha : Measurable a) (hbr : BoundedBranches T a) (hq : 1 ≤ q)
    (hn : NeutralGrids μ T (τ q) m)
    (hmesh : HasMesh X) (hg : MixedCoordinates μ T a U q τ χ rank) :
    ∃ δ, FlagFormula μ T L q χ δ ∧
      ∀ i, i < q → δ (i+1) - δ i ≤ (rank (i+1) : ℝ) := by
  obtain ⟨P, hp⟩ := H.common ht.measurable ha hbr
  have ho : ObservationData μ T (L q) (PartialEntropy.value (L q).alg μ T) := by
    obtain ⟨V, hV, hv, hinj⟩ := H.generates ht q hq le_rfl
    refine ⟨?_, generating_of_injOn ht.measurable (L q).meas hV hv hinj, ?_⟩
    · rw [(hp q le_rfl).refinement ht.measurable]
      exact le_sup_right
    · rw [(hp q le_rfl).entropy ht.measurable]
      exact (hp q le_rfl).oneStep ht.measurable
  have hend := hn.endpoint ht ha hbr ho H.full fun x hx y hy hxy hleaf =>
    ((H.codes q hq le_rfl).on_core x hx y hy).mpr ⟨hxy, hleaf⟩
  exact complete_flag_of_windows ht hq H.zero hend (H.generates ht) H.nested hp
    (fun _ hi => H.positive _ (Nat.succ_pos _) hi)
    (fun _ hi => (H.shrinks ht _ (Nat.succ_pos _) hi).onPieces) (H.windows ht hg hp) hmesh

end Recurrent
end LedrappierYoung
