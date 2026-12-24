import LedrappierYoung.ChartCompare
import LedrappierYoung.FastDimension
import LedrappierYoung.TransverseRank

/-!
# A fast flag formula from geometric inputs

At the first level a logarithmic secant estimate gives the ball comparison.
At every subsequent level one needs an upper size estimate on refined atoms
and an adapted transverse chart. All relative probability estimates are proved
from these hypotheses and the common refinement of the tower.
-/

open MeasureTheory Metric Set Filter InvariantGraphs InvariantGraphs.Nonuniform
open SmoothDynamics.ConditionalPlaques SmoothDynamics.GrowthTransport
open InvariantGraphs.RateBridge InvariantGraphs.LedrappierYoung

namespace LedrappierYoung.Fast.Tower

variable {X I : Type} [MetricSpace X] [MeasurableSpace X] [CompactSpace X] [BorelSpace X]
    [mI : MeasurableSpace I] [StandardBorelSpace I] [Fintype I] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : X ≃ X} {ε D : ℝ} {ρ : ℕ → ℝ} {q i m : ℕ}
    {a : X → I} {L : ℕ → Label X} (H : Tower μ T ε D ρ q a L)
include H

omit [Fintype I] [StandardBorelSpace I] [IsProbabilityMeasure μ] [CompactSpace X] [BorelSpace X] in
/-- A sharp tube cutoff is one way of supplying the outer size estimate. -/
theorem shrinks_of_cutoff (hi : 1 ≤ i) (hiq : i ≤ q) {χ : ℝ}
    (hc : ρ i ≤ Real.exp (-χ)) : Shrinks μ T (L i) χ := by
  intro δ hd
  have hD := H.scales.mesh.trans_le H.scales.size
  have hlim := rate_le_scale ((hasRate_const (mul_pos (by norm_num : (0:ℝ) < 2) hD)).mul
    (scale_rate (-χ))) (show 0 + -χ < -χ + δ by linarith)
  have hi' : Function.LeftInverse T.symm T := T.symm_apply_apply
  filter_upwards with x
  filter_upwards [hlim] with n hn
  intro y he
  have ht := ((H.codes i hi hiq _ _).mp he).2 n
  rw [hi'.iterate n x, hi'.iterate n y] at ht
  have hb := ht.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (H.scales.pos i hi hiq).le hc n) hD.le)
  rw [scale, Real.exp_nat_mul] at hn
  exact hb.trans_lt ((show D * Real.exp (-χ) ^ n < 2 * D * Real.exp (-χ) ^ n from
    mul_lt_mul_of_pos_right (by linarith) (by positivity)).trans_le hn)

/-- Compare the finite word law with the refined atom on any positive level. -/
theorem name_mass (ht : Measurable T) (hi : 1 ≤ i) (hiq : i ≤ q) :
    let P : Block X := ⟨I, inferInstance, mI, inferInstance, a ∘ T, H.measurable.comp ht⟩
    ∀ᵐ x ∂μ, (fun n => (names ht P n).mass (L i).l μ x) = cylinder μ T L i x := by
  intro P
  filter_upwards [ae_same_label (μ := μ) (L i).meas] with x hx
  funext n
  simp only [RateBridge.cylinder, ite_eq_right (Nat.ne_of_gt hi)]
  apply measureReal_congr
  filter_upwards [hx] with y hy
  exact names_iff (L := L i) ht P (H.step i hi hiq) hy n

/-- Both mass comparisons, including the subexponential loss, follow from
the transverse chart and the outer size of the coarser cylinders. -/
theorem transverse_comparison (ht : Ergodic T μ) (hi : 1 ≤ i) (hiq : i < q)
    {χ : ℝ} (hχ : 0 < χ) (hmesh : HasMesh X) (hsh : ShrinksOnPieces μ T (L (i+1)) χ)
    (hb : HolderBound μ T (L (i+1)) (L i) m χ) :
    ∀ᵐ x ∂μ, Relative χ (balls μ L i x) (balls μ L (i+1) x)
      (cylinder μ T L i x) (cylinder μ T L (i+1) x) := by
  let P : Block X := ⟨I, inferInstance, mI, inferInstance, a ∘ T, H.measurable.comp ht.measurable⟩
  have he := H.name_mass ht.measurable hi hiq.le
  have he' := H.name_mass ht.measurable (Nat.succ_pos i) hiq
  have hyp := cylinder_rate (L := L) ht hi (H.observation ht.measurable i hi hiq.le)
  have hrel := hb.relative ht hχ hmesh hsh (H.nested _ _ hi (Nat.le_succ _) hiq) P
    (H.step (i+1) (Nat.succ_pos _) hiq) (by
      filter_upwards [he, hyp] with x hx hx'
      rw [hx]
      exact hx')
  filter_upwards [he, he', hrel] with x hx hy hz
  rw [hx, hy] at hz
  unfold RateBridge.balls
  simp only [ite_eq_right (Nat.ne_of_gt hi), ite_eq_right (Nat.succ_ne_zero i)]
  exact hz

/-- Exact dimensions, partial entropy identities, total entropy and
individual transverse rank bounds. This theorem does not assume any
relative comparison of conditional masses. -/
theorem formula_of_holder (ht : Ergodic T μ) (hfull : Full T ε D (ρ q))
    {φ : X → ℝ} {ω : ℝ → ℝ} (hφ : Integrable φ μ)
    (hω : Modulus ω) (hf : ∀ᵐ x ∂μ, PairRatio T (Tube T (ρ 1) D) φ ω x)
    {χ : ℕ → ℝ} (hc : ∀ i, 1 ≤ i → i ≤ q → 0 < χ i) (he : χ 1 = ∫ x, φ x ∂μ)
    (hmesh : HasMesh X) {rank : ℕ → ℕ}
    (hsh : ∀ i, 1 ≤ i → i < q → ShrinksOnPieces μ T (L (i+1)) (χ (i+1)))
    (hb : ∀ i, 1 ≤ i → i < q →
      HolderBound μ T (L (i+1)) (L i) (rank (i+1)) (χ (i+1))) :
    ∃ δ : ℕ → ℝ, FlagFormula μ T L q χ δ ∧
      ∀ i, 1 ≤ i → i < q → δ (i+1) - δ i ≤ (rank (i+1) : ℝ) := by
  obtain ⟨δ, hδ⟩ := H.formula_of_transverse ht hfull hφ hω hf hc he fun i hi hiq =>
    H.transverse_comparison ht hi hiq (hc _ (Nat.succ_pos _) hiq) hmesh (hsh i hi hiq) (hb i hi hiq)
  exact ⟨δ, hδ, fun i hi hiq => (H.transverse_rank ht hi hiq (hc _ (Nat.succ_pos _) hiq)
    hδ ((hb i hi hiq).bound (hc _ (Nat.succ_pos _) hiq))).2⟩

/-- Pointwise Lipschitz coordinates and a size estimate on entire refined
atoms suffice, as a special case of the estimates on measurable pieces. -/
theorem formula_of_adapted (ht : Ergodic T μ) (hfull : Full T ε D (ρ q))
    {φ : X → ℝ} {ω : ℝ → ℝ} (hφ : Integrable φ μ)
    (hω : Modulus ω) (hf : ∀ᵐ x ∂μ, PairRatio T (Tube T (ρ 1) D) φ ω x)
    {χ : ℕ → ℝ} (hc : ∀ i, 1 ≤ i → i ≤ q → 0 < χ i) (he : χ 1 = ∫ x, φ x ∂μ)
    (hmesh : HasMesh X) {rank : ℕ → ℕ}
    (hsh : ∀ i, 1 ≤ i → i < q → Shrinks μ T (L (i+1)) (χ (i+1)))
    (hb : ∀ i, 1 ≤ i → i < q →
      AdaptedBound μ T (L (i+1)) (L i) (rank (i+1)) (χ (i+1))) :
    ∃ δ : ℕ → ℝ, FlagFormula μ T L q χ δ ∧
      ∀ i, 1 ≤ i → i < q → δ (i+1) - δ i ≤ (rank (i+1) : ℝ) := by
  exact H.formula_of_holder ht hfull hφ hω hf hc he hmesh
    (fun i hi hiq => (hsh i hi hiq).onPieces) (fun i hi hiq => (hb i hi hiq).holder)

end LedrappierYoung.Fast.Tower
