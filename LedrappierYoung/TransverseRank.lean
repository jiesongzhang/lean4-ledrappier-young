import LedrappierYoung.FastFlag
import LedrappierYoung.TransverseChart

/-!
# Individual bounds between positive levels of the fast flag

The entropy estimate uses only the common refinement and the one-step
transverse charts. The dimension statement separately uses the relation
between entropy and dimension supplied by a flag formula.
-/

open MeasureTheory MeasurableSpace ErgodicTheory.Entropy InvariantGraphs
open InvariantGraphs.PartitionBridge InvariantGraphs.LedrappierYoung

namespace LedrappierYoung.Fast.Tower

variable {X I : Type} [MetricSpace X] [MeasurableSpace X] [CompactSpace X] [BorelSpace X]
    [MeasurableSpace I] [StandardBorelSpace I] [Fintype I] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : X ≃ X} {ε D : ℝ} {ρ : ℕ → ℝ} {q i m : ℕ}
    {a : X → I} {L : ℕ → Label X} (H : Tower μ T ε D ρ q a L)
include H

/-- Identify the canonical supremum at a positive level without assuming
that KS entropy is finite. -/
theorem flag_entropy_eq (ht : Measurable T) (hi : 1 ≤ i) (hiq : i ≤ q) :
    flagEntropy μ T L i =
      condEntropy μ (L i).alg (symbol μ (H.measurable.comp ht)).cells := by
  simp only [flagEntropy, dimProfile, ite_eq_right (Nat.ne_of_gt hi)]
  exact IsLUB.csSup_eq (H.observation ht i hi hiq).step PartialEntropy.costs_nonempty

/-- A bound for the individual gap. It applies to a proper subflag and
does not require relative mass comparisons or any dimension hypothesis. -/
theorem transverse_entropy (ht : Ergodic T μ) (hi : 1 ≤ i) (hiq : i < q)
    {χ : ℝ} (hχ : 0 ≤ χ) (hb : TransverseBound μ T (L (i+1)) (L i) m χ) :
    0 ≤ flagEntropy μ T L (i+1) - flagEntropy μ T L i ∧
      flagEntropy μ T L (i+1) - flagEntropy μ T L i ≤ χ * m := by
  have hj := Nat.succ_pos i
  rw [H.flag_entropy_eq ht.measurable hj hiq, H.flag_entropy_eq ht.measurable hi hiq.le]
  refine ⟨sub_nonneg.mpr (condEntropy_mono_of_le
    (H.nested i (i+1) hi (Nat.le_succ _) hiq) (L i).le _), ?_⟩
  apply hb.entropy_gap ht hχ
  rw [symbol_alg, sup_comm]
  exact ((H.codes _ hj hiq).refinement ht.measurable H.measurable H.fine H.scales.mesh
    H.scales.size (H.scales.pos _ hj hiq)
    ((H.scales.order _ q hj hiq le_rfl).trans H.scales.last.le) (H.scales.gap _ hj hiq)).ge

/-- Only the single increment identity is needed for this rank bound. -/
theorem transverse_rank_of_step (ht : Ergodic T μ) (hi : 1 ≤ i) (hiq : i < q)
    {χ γ : ℝ} (hχ : 0 < χ)
    (he : flagEntropy μ T L (i+1) - flagEntropy μ T L i = χ * γ)
    (hb : TransverseBound μ T (L (i+1)) (L i) m χ) :
    0 ≤ γ ∧ γ ≤ (m : ℝ) := by
  have hu := H.transverse_entropy ht hi hiq hχ.le hb
  rw [he] at hu
  exact ⟨(mul_nonneg_iff_of_pos_left hχ).mp hu.1, le_of_mul_le_mul_left hu.2 hχ⟩

/-- Apply the preceding estimate to consecutive conditional dimensions. -/
theorem transverse_rank (ht : Ergodic T μ) (hi : 1 ≤ i) (hiq : i < q)
    {χ δ : ℕ → ℝ} (hχ : 0 < χ (i+1)) (h : FlagFormula μ T L q χ δ)
    (hb : TransverseBound μ T (L (i+1)) (L i) m (χ (i+1))) :
    0 ≤ δ (i+1) - δ i ∧ δ (i+1) - δ i ≤ (m : ℝ) :=
  H.transverse_rank_of_step ht hi hiq hχ (h.step i hiq) hb

end LedrappierYoung.Fast.Tower
