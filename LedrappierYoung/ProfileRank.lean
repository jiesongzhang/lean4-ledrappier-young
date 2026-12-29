import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.Floor

/-!
# Recovering the positive rank from a volume profile

Once a positive threshold is smaller than every positive exponent,
the drop from the profile at zero is exactly the threshold times the
total positive multiplicity. A fixed sequence of thresholds suffices
to read this multiplicity measurably.
-/

open Filter
open scoped Topology

namespace LedrappierYoung

/-- Total positive multiplicity read from the right-hand slopes at zero. -/
noncomputable def profileRank (F : ℝ → ℝ) : ℕ :=
  ⌊limsup (fun n : ℕ => ((n : ℝ) + 1) * (F 0 - F ((n : ℝ) + 1)⁻¹)) atTop⌋₊

theorem measurable_profileRank {X : Type} [MeasurableSpace X] {f : X → ℝ → ℝ}
    (hm : ∀ s, Measurable (fun x => f x s)) :
    Measurable (fun x => profileRank (f x)) := by
  exact (Measurable.limsup (f := fun (n : ℕ) x =>
    ((n : ℝ) + 1) * (f x 0 - f x ((n : ℝ) + 1)⁻¹))
      fun n => measurable_const.mul ((hm 0).sub (hm ((n : ℝ) + 1)⁻¹))).nat_floor

/-- For a finite spectrum, these slopes eventually equal the sum of
the multiplicities of all strictly positive exponents. -/
theorem profileRank_eq {k : ℕ} (lam : Fin k → ℝ) (m : Fin k → ℕ) {F : ℝ → ℝ}
    (h0 : F 0 = ∑ j : Fin k with 0 < lam j, lam j * m j)
    (h : ∀ n : ℕ, F ((n : ℝ) + 1)⁻¹ = ∑ j : Fin k with ((n : ℝ) + 1)⁻¹ < lam j,
      (lam j - ((n : ℝ) + 1)⁻¹) * m j) :
    profileRank F = ∑ j : Fin k with 0 < lam j, m j := by
  have ht : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hs (j : Fin k) : ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1)⁻¹ < lam j ↔ 0 < lam j := by
    by_cases hj : 0 < lam j
    · filter_upwards [ht.eventually (gt_mem_nhds hj)] with n hn using iff_of_true hn hj
    · exact .of_forall fun n => iff_of_false
        (not_lt.mpr ((not_lt.mp hj).trans (show 0 ≤ ((n : ℝ) + 1)⁻¹ by positivity))) hj
  have he : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (F 0 - F ((n : ℝ) + 1)⁻¹))
      atTop (𝓝 ((∑ j : Fin k with 0 < lam j, m j : ℕ) : ℝ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_all.mpr hs] with n hn
    have hset : (Finset.univ.filter fun j : Fin k => ((n : ℝ) + 1)⁻¹ < lam j) =
        Finset.univ.filter (fun j => 0 < lam j) :=
      Finset.filter_congr fun j _ => hn j
    symm
    rw [h0, h n, hset, ← Finset.sum_sub_distrib, Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← sub_mul, sub_sub_cancel, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  unfold profileRank
  rw [he.limsup_eq, Nat.floor_natCast]

end LedrappierYoung
