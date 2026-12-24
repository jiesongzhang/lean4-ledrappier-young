import LedrappierYoung.Blocks
import InvariantGraphs.Partitions

/-!
# Comparing mass ratios after a change of label

The estimates use products so that no division by a conditional probability
is required. The cost is quadratic in time and independent of the alphabet
sizes of all blocks.
-/

open MeasureTheory Filter InvariantGraphs

namespace LedrappierYoung.Block

variable {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {L F : Label X}

/-- Compare the probability of the remaining observation `P` after `D`
under the two labels. Forgetting `D` on the fine side can only increase
the joint mass. -/
theorem lower_ratio (hlf : L.alg ≤ F.alg) (P D : ℕ → Block X) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop,
      (D n).mass F.l μ x * ((D n).pair (P n)).mass L.l μ x ≤
        ((n : ℝ) + 1)^2 * ((D n).mass L.l μ x * (P n).mass F.l μ x) := by
  have h := ae_likelihood (μ := μ) (I := fun n => (P n).I) (p := fun n => (P n).read)
    (fun n i => (P n).meas (measurableSet_singleton i))
    (A := fun n => (D n).info L.l) (B := fun n => (D n).info F.l)
    (fun n => by rw [info_eq, info_eq]; exact sup_le_sup hlf le_rfl)
    (fun n => (together_meas F.l F.meas _).comap_le)
  filter_upwards [h, ae_all_iff.mpr fun n => chain (μ := μ) L.meas (D n) (P n),
    ae_all_iff.mpr fun n => chain (μ := μ) F.meas (D n) (P n)] with x hx hl hf
  filter_upwards [hx] with n hn
  have hp : ((D n).pair (P n)).mass F.l μ x ≤ (P n).mass F.l μ x := by
    unfold mass
    rw [pair_cell]
    exact measureReal_mono Set.inter_subset_right
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hp (mass_nonneg L.l (D n) x)) (sq_nonneg _))
  rw [hl n, hf n]
  have h' := mul_le_mul_of_nonneg_left hn
    (mul_nonneg (mass_nonneg (μ := μ) L.l (D n) x) (mass_nonneg (μ := μ) F.l (D n) x))
  unfold cell
  convert h' using 1 <;> ring

/-- If the fine label recovers both the coarse label and `S`, then
the likelihood of `D` given the coarse label and `S` is eventually
bounded by its likelihood given the fine label up to a quadratic loss. -/
theorem upper_ratio (D S : ℕ → Block X) (hs : ∀ n, (S n).info L.l ≤ F.alg) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop,
      ((S n).pair (D n)).mass L.l μ x ≤
        ((n : ℝ) + 1)^2 * ((S n).mass L.l μ x * (D n).mass F.l μ x) := by
  have h := ae_likelihood (μ := μ) (I := fun n => (D n).I) (p := fun n => (D n).read)
    (fun n i => (D n).meas (measurableSet_singleton i))
    (A := fun n => (S n).info L.l) (B := fun _ => F.alg) hs (fun _ => F.le)
  filter_upwards [h, ae_all_iff.mpr fun n => chain (μ := μ) L.meas (S n) (D n)]
    with x hx hc
  filter_upwards [hx] with n hn
  rw [hc n, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hn (mass_nonneg L.l (S n) x)

end LedrappierYoung.Block
