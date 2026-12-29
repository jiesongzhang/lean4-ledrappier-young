import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Order.Zorn
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Bases

/-!
# Comparing two measures at a common centre

At a fixed scale take a maximal separated family of bad centres.
The small balls are disjoint and the doubled balls cover the bad set.
This gives a probability bound without a doubling or dimension assumption.
No regularity of the sequence of radii is required.
-/

open MeasureTheory Metric Filter Set TopologicalSpace
open scoped ENNReal

namespace LedrappierYoung

variable {X : Type} [MetricSpace X]

private theorem separated_ball_cover (A : Set X) {r : ℝ} (hr : 0 < r) :
    ∃ s : Set X, s ⊆ A ∧
      (Pairwise fun x y : s => Disjoint (ball x.val r) (ball y.val r)) ∧
      A ⊆ ⋃ x : s, ball x.val (2 * r) := by
  let S := {s : Set X | s ⊆ A ∧ s.Pairwise (fun x y => 2 * r ≤ dist x y)}
  have hz : ∃ s, Maximal (· ∈ S) s := by
    apply zorn_subset
    intro c hc hchain
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun _ h => subset_sUnion_of_mem h⟩
    · intro x hx
      obtain ⟨t, ht, hxt⟩ := mem_sUnion.mp hx
      exact (hc ht).1 hxt
    · intro x hx y hy hxy
      obtain ⟨u, hu, hxu⟩ := mem_sUnion.mp hx
      obtain ⟨v, hv, hyv⟩ := mem_sUnion.mp hy
      obtain ⟨w, hw, huw, hvw⟩ := hchain.directedOn u hu v hv
      exact (hc hw).2 (huw hxu) (hvw hyv) hxy
  obtain ⟨s, ⟨hs, hsep⟩, hmax⟩ := hz
  refine ⟨s, hs, ?_, ?_⟩
  · intro x y hxy
    apply ball_disjoint_ball
    rw [← two_mul]
    exact hsep x.property y.property (fun h => hxy (Subtype.ext h))
  · intro x hx
    apply mem_iUnion.mpr
    by_contra h
    have hdist (y : X) (hy : y ∈ s) : 2 * r ≤ dist x y :=
      le_of_not_gt fun hxy => h ⟨⟨y, hy⟩, mem_ball.mpr hxy⟩
    have hi : insert x s ∈ S := by
      refine ⟨insert_subset hx hs, pairwise_insert.mpr ⟨hsep, fun y hy _ => ?_⟩⟩
      exact ⟨hdist y hy, (hdist y hy).trans_eq (dist_comm x y)⟩
    have hxs : x ∈ s := hmax hi (subset_insert _ _) (mem_insert _ _)
    exact h ⟨⟨x, hxs⟩, mem_ball_self (by positivity)⟩

variable [MeasurableSpace X] [SecondCountableTopology X] [BorelSpace X]

/-- A weak probability bound at a single scale. The bad set need not
be measurable, since the estimate also bounds its outer measure. -/
theorem mass_comparison_bound (α β : Measure X) [IsProbabilityMeasure α]
    [IsProbabilityMeasure β] {K r : ℝ} (hK : 0 < K) (hr : 0 < r) :
    β.real {x | K * β.real (ball x (2 * r)) < α.real (ball x r)} ≤ 1 / K := by
  let A := {x | K * β.real (ball x (2 * r)) < α.real (ball x r)}
  obtain ⟨s, hs, hd, hcover⟩ := separated_ball_cover A hr
  letI : Countable s := Pairwise.countable_of_isOpen_disjoint
    (s := fun x : s => ball x.val r) hd (fun _ => isOpen_ball)
    (fun x => ⟨x.val, mem_ball_self hr⟩)
  have h : ENNReal.ofReal K * β A ≤ 1 := by
    calc
      _ ≤ ENNReal.ofReal K * ∑' x : s, β (ball x.val (2 * r)) :=
        mul_le_mul_right (le_trans (measure_mono hcover) (measure_iUnion_le _)) _
      _ = ∑' x : s, ENNReal.ofReal K * β (ball x.val (2 * r)) := by
        rw [ENNReal.tsum_mul_left]
      _ ≤ ∑' x : s, α (ball x.val r) := by
        refine tsum_le_tsum fun x => ?_
        apply (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (measure_ne_top _ _)) (measure_ne_top _ _)).mp
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK.le]
        exact le_of_lt (hs x.property)
      _ = α (⋃ x : s, ball x.val r) :=
        (measure_iUnion (f := fun x : s => ball x.val r) hd (fun _ => measurableSet_ball)).symm
      _ ≤ 1 := prob_le_one
  have h' := ENNReal.toReal_mono ENNReal.one_ne_top h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK.le, ENNReal.toReal_one] at h'
  exact (le_div_iff₀' hK).mpr h'

/-- Almost surely for the second measure, the mass of the first on the
small ball is bounded by a polynomial times that of the second on the
doubled ball, eventually along any prescribed sequence of radii. -/
theorem ae_mass_comparison (α β : Measure X) [IsProbabilityMeasure α]
    [IsProbabilityMeasure β] (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) :
    ∀ᵐ x ∂β, ∀ᶠ n : ℕ in atTop, α.real (ball x (r n)) ≤
      ((n : ℝ) + 1)^2 * β.real (ball x (2 * r n)) := by
  let bad (n : ℕ) := {x | ((n : ℝ) + 1)^2 * β.real (ball x (2 * r n)) <
    α.real (ball x (r n))}
  have hs : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1)^2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  have hsum : (∑' n, β (bad n)) ≠ ∞ := by
    refine ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (tsum_le_tsum fun n => ?_)
    rw [← ENNReal.ofReal_toReal (measure_ne_top β (bad n))]
    exact ENNReal.ofReal_le_ofReal (mass_comparison_bound α β
      (K := ((n : ℝ) + 1)^2) (by positivity) (hr n))
  filter_upwards [ae_eventually_notMem hsum] with x hx
  exact hx.mono fun _ hn => le_of_not_gt hn

end LedrappierYoung
