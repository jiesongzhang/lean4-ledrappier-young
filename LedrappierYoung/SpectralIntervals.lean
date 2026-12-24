import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith

/-!
# Intervals for the outer spectral blocks

A finite band above a strict cutoff leaves room for an intermediate
rate. Reflection gives the corresponding statement below a cutoff.
Empty blocks admit a zero-width interval on the required side.
-/

namespace LedrappierYoung

/-- Enclose a finite block above a strict cutoff in a backward growth interval. -/
theorem upper_band {ι : Type} (s : Finset ι) (f : ι → ℝ) {t : ℝ}
    (h : ∀ j ∈ s, t < f j) :
    ∃ c σ l : ℝ, 0 ≤ σ ∧ (∀ j ∈ s, -f j ≤ c + σ ∧ f j ≤ -c + σ) ∧
      c + σ < -l ∧ t < l := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨-(t + 2), 0, t + 1, le_rfl, by simp, by linarith, by linarith⟩
  obtain ⟨a, ha, hmin⟩ := s.exists_min_image f hs
  obtain ⟨b, hb, hmax⟩ := s.exists_max_image f hs
  refine ⟨-(f a + f b) / 2, (f b - f a) / 2, (t + f a) / 2, ?_, ?_, ?_, ?_⟩
  · linarith only [hmin b hb]
  · intro j hj
    constructor <;> linarith only [hmin j hj, hmax j hj]
  · linarith only [h a ha]
  · linarith only [h a ha]

variable {k : ℕ} {lam : Fin k → ℝ} {i : Fin k} {t τ : ℝ}

/-- Place the backward exponents of all faster directions strictly below `-t`. -/
theorem faster_interval (h : ∀ j < i, t < lam j) :
    ∃ c σ l : ℝ, 0 ≤ σ ∧ (∀ j ∈ Finset.Iio i, -lam j ≤ c + σ ∧ lam j ≤ -c + σ) ∧
      c + σ < -l ∧ t < l :=
  upper_band _ lam fun j hj => h j (Finset.mem_Iio.mp hj)

/-- Place the backward exponents of all slower directions strictly above `-τ`. -/
theorem slower_interval (h : ∀ j > i, lam j < τ) :
    ∃ b ξ ν : ℝ, 0 ≤ ξ ∧ (∀ j ∈ Finset.Ioi i, -lam j ≤ b + ξ ∧ lam j ≤ -b + ξ) ∧
      -ν < b - ξ ∧ ν < τ := by
  obtain ⟨c, σ, l, hσ, hb, hl, ht⟩ :=
    upper_band (Finset.Ioi i) (fun j => -lam j) (t := -τ)
      fun j hj => neg_lt_neg (h j (Finset.mem_Ioi.mp hj))
  refine ⟨-c, σ, -l, hσ, ?_, by linarith only [hl], by linarith only [ht]⟩
  intro j hj
  simpa only [neg_neg] using (hb j hj).symm

end LedrappierYoung
