import LedrappierYoung.NeutralEndpoint
import LedrappierYoung.RecurrentFormula

/-!
# A neutral terminal band for the recurrent flag

The geometric hypothesis only compares chords on large sets inside
a common past. A summable choice of exceptional measures makes the
upper bound imply separation on a single conull set.
-/

open MeasureTheory Set Filter InvariantGraphs InvariantGraphs.LedrappierYoung
open InvariantGraphs.PartitionBridge SmoothDynamics.Subordinate SmoothDynamics.FastLeaves
open ErgodicTheory.Entropy

namespace LedrappierYoung.Recurrent

variable {X I : Type} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ X} {a : X → I} {q m : ℕ} {τ χ : ℕ → ℝ} {U E : Set X}
    {L : ℕ → Label X} {rank : ℕ → ℕ}

/-- Coordinates of a neutral section inside each past. The fast
error rate exceeds the last cutoff. There is no contraction
assumption on entire past fibres. -/
def NeutralSections (μ : Measure X) (T : X ≃ X) (a : X → I) (U : Set X)
    (t : ℝ) (m : ℕ) : Prop :=
  ∃ f > max 0 t, ∀ ε > (0 : ℝ), ε < f →
    ∃ π : X → Fin m → ℝ, Measurable π ∧ (∀ x, ‖π x‖ ≤ 1) ∧
      ∀ β > (0 : ℝ), ∃ (V : Set X) (C : ℝ), MeasurableSet V ∧ μ.real Vᶜ < β ∧
        1 ≤ C ∧ ∀ x ∈ V, x ∈ U → ∀ y ∈ V, y ∈ U → past T a x = past T a y →
          BackwardControl T x y (dist (π x) (π y)) (-ε) ε f C

variable [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure μ]
    [MeasurableSpace I] [StandardBorelSpace I]

theorem Tower.neutral_charts (H : Tower μ T a U q τ χ E L) (hq : 1 ≤ q)
    (hi : Measurable T.symm) (ha : Measurable a) (hn : NeutralSections μ T a U (τ q) m) :
    NeutralCharts μ T (pastLabel T hi ha) (L q) m := by
  obtain ⟨f, hf, hn⟩ := hn
  obtain ⟨hf₀, hqf⟩ := max_lt_iff.mp hf
  refine ⟨f, hf₀, fun ε hε hε' => ?_⟩
  obtain ⟨π, hm, hb, hv⟩ := hn ε hε hε'
  choose V C hV hμ hC hv' using fun n : ℕ => hv _ (Real.exp_pos ((n:ℝ) * (-1)))
  have hsum : Summable (fun n => μ.real (V n)ᶜ) :=
    Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) (fun n => (hμ n).le)
      (Real.summable_exp_nat_mul_iff.mpr (by norm_num : (-1 : ℝ) < 0))
  have hnull : (∑' n, μ (V n)ᶜ) ≠ ⊤ := by
    simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      using hsum.tsum_ofReal_ne_top
  let W := {x | ∀ᶠ n in atTop, x ∈ V n}
  have hw : ∀ᵐ x ∂μ, x ∈ W := by
    filter_upwards [ae_eventually_notMem hnull] with x hx
    exact hx.mono fun _ h => not_not.mp h
  refine ⟨π, E ∩ W, hm, hb, H.full.and hw, ?_, ?_⟩
  · intro x hx y hy hp he
    obtain ⟨i, hxi, hyi⟩ := (hx.2.and hy.2).exists
    have hc := hv' i x hxi (H.subset hx.1) y hyi (H.subset hy.1) hp
    apply ((H.codes q hq le_rfl).on_core _ hx.1 _ hy.1).mpr
    refine ⟨hp, mem_iff_exp_bound.mpr ⟨f, hqf, C i, zero_le_one.trans (hC i),
      Eventually.of_forall fun n => ?_⟩⟩
    simpa only [he, dist_self, mul_zero, zero_add, scale, mul_comm (-f)] using hc.upper n
  · intro β hβ
    obtain ⟨K, c, hK, hk, hc, h⟩ := hv β hβ
    have he : (K ∩ E)ᶜ =ᵐ[μ] Kᶜ := H.full.mono fun x hx => by simp [hx]
    exact ⟨K ∩ E, c, hK.inter H.measurable, (measureReal_congr he).trans_lt hk, hc,
      fun x hx y hy => h x hx.1 (H.subset hx.2) y hy.1 (H.subset hy.2)⟩


/-- The last level may refine the observed past strictly, even on
every set of positive measure. -/
theorem Tower.formula_of_neutral [Countable I] (H : Tower μ T a U q τ χ E L)
    (ht : Ergodic T μ) (ha : Measurable a) (hbr : BoundedBranches T a) (hq : 1 ≤ q)
    (hn : NeutralSections μ T a U (τ q) m)
    (hmesh : HasMesh X) (hg : MixedCoordinates μ T a U q τ χ rank) :
    ∃ δ, FlagFormula μ T L q χ δ ∧
      ∀ i, i < q → δ (i+1) - δ i ≤ (rank (i+1) : ℝ) := by
  let f : X ≃ᵐ X := ⟨T, ht.measurable, GeometricBound.inverse_measurable ht.measurable⟩
  have hi : Ergodic T.symm μ := Ergodic.symm (e := f) ht
  obtain ⟨P, hp⟩ := H.common ht.measurable ha hbr
  have ho : ObservationData μ T (L q) (PartialEntropy.value (L q).alg μ T) := by
    obtain ⟨V, hV, hv, hinj⟩ := H.generates ht q hq le_rfl
    refine ⟨?_, generating_of_injOn ht.measurable (L q).meas hV hv hinj, ?_⟩
    · rw [(hp q le_rfl).refinement ht.measurable]
      exact le_sup_right
    · rw [(hp q le_rfl).entropy ht.measurable]
      exact (hp q le_rfl).oneStep ht.measurable
  have hend := (H.neutral_charts hq hi.measurable ha hn).endpoint ht hi ha hbr ho
  exact complete_flag_of_windows ht hq H.zero hend (H.generates ht) H.nested hp
    (fun _ hi => H.positive _ (Nat.succ_pos _) hi)
    (fun _ hi => (H.shrinks ht _ (Nat.succ_pos _) hi).onPieces) (H.windows ht hg hp) hmesh

/-- Geometric inputs alone suffice. The measurable flag and its entropy
endpoint are both constructed in the proof. -/
theorem Data.formula_of_neutral [Countable I] (D : Data μ T a U q τ χ) (ht : Ergodic T μ)
    (hi : Continuous T.symm) (ha : Measurable a) (hbr : BoundedBranches T a) (hq : 1 ≤ q)
    (hn : NeutralSections μ T a U (τ q) m) (hmesh : HasMesh X)
    (hg : MixedCoordinates μ T a U q τ χ rank) :
    ∃ E L, Tower μ T a U q τ χ E L ∧ ∃ δ, FlagFormula μ T L q χ δ ∧
      ∀ i, i < q → δ (i+1) - δ i ≤ (rank (i+1) : ℝ) := by
  obtain ⟨E, L, H⟩ := D.exists_tower ht hi ha
  exact ⟨E, L, H, H.formula_of_neutral ht ha hbr hq hn hmesh hg⟩

end LedrappierYoung.Recurrent
