import LedrappierYoung.DerivativePatch
import LedrappierYoung.LocalSections

/-!
# An entropy flag from derivative bounds in moving charts

At interior levels only the coarse fast pairs need common charts. At
the last level we require overlap for every backward tracking pair and
a strictly negative upper bound on the remaining slow exponents. These
two hypotheses imply the terminal entropy condition by compactness.
-/

open MeasureTheory Set Metric SmoothDynamics.Subordinate SmoothDynamics.FastLeaves
open scoped NNReal

namespace LedrappierYoung.Recurrent

variable {X : Type} [MetricSpace X] [MeasurableSpace X] {μ : Measure X} {T : X ≃ X}
    {U : Set X} {ρ : X → ℝ} {q : ℕ} {τ χ : ℕ → ℝ} {rank : ℕ → ℕ} {s : ℝ}

/-- This criterion uses derivative data on convex coordinate domains.
The observation, fast graphs, transverse coordinates and estimates,
and membership in the last leaf are all conclusions. -/
structure PesinCharts (μ : Measure X) (T : X ≃ X) (U : Set X) (ρ : X → ℝ)
    (q : ℕ) (τ χ : ℕ → ℝ) (rank : ℕ → ℕ) : Prop where
  measurable : MeasurableSet U
  full : ∀ᵐ x ∂μ, x ∈ U
  invariant : ∀ x, T x ∈ U ↔ x ∈ U
  nonempty : 1 ≤ q
  top : ∀ x y, dist (T x) (T y) ≤ Real.exp (τ 0) * dist x y
  gap : ∀ i, i < q → max 0 (τ (i+1)) < χ (i+1)
  patches : ∀ i, i < q → χ (i+1) < τ i ∧ ∃ f > τ i, ∀ z ∈ U,
    ∃ l ν : ℝ, f < l ∧ ν < τ (i+1) ∧ (i+1 = q → ν < 0) ∧
      DerivativePatch T (U ∩ closedBall z (ρ z))
        (if i+1 = q then Tracks T ρ else localPair T ρ τ (i+1))
        (rank (i+1)) l (χ (i+1)) ν f

namespace PesinCharts

variable [CompactSpace X] (G : PesinCharts μ T U ρ q τ χ rank)
include G

/-- Even with a positive last cutoff the slow cone is excluded.
The negative gap first gives a test at a negative cutoff. -/
theorem terminal {x y : X} (hx : x ∈ U) (hy : y ∈ U) (h : Tracks T ρ x y) :
    y ∈ leaf T (τ q) x := by
  have hq := G.nonempty
  obtain ⟨i, hi⟩ : ∃ i, i + 1 = q := ⟨q-1, by omega⟩
  have hi' : i < q := by omega
  obtain ⟨hχ, f, hf, hh⟩ := G.patches i hi'
  obtain ⟨l, ν, hl, _, hn, hp⟩ := hh x hx
  rw [ite_eq_left hi] at hp
  have hd : dist x y ≤ ρ x := h 0
  exact hp.contracts (hn hi) (hi ▸ (max_lt_iff.mp (G.gap i hi')).2)
    (max_lt_iff.mp (G.gap i hi')).1 (hχ.trans hf) hl
    ⟨hx, mem_closedBall_self (dist_nonneg.trans hd)⟩
    ⟨hy, mem_closedBall.mpr ((dist_comm _ _).trans_le hd)⟩ h

variable [IsProbabilityMeasure μ]

/-- Build local sections and discharge the terminal hypothesis on the
whole regular set. No choice of a partition has been made yet. -/
theorem sections : LocalSections μ T U ρ q τ χ rank := by
  refine ⟨G.measurable, G.full, G.invariant, G.nonempty, G.top, G.gap, ?_,
    univ, MeasurableSet.univ, by simp, fun _ _ hx _ hy h => G.terminal hx hy h⟩
  intro i hi
  obtain ⟨hχ, f, hf, hh⟩ := G.patches i hi
  refine ⟨hχ, f, hf, fun z hz => ?_⟩
  obtain ⟨l, ν, hl, hn, _, hp⟩ := hh z hz
  refine RateBand.of_derivative hp hn (max_lt_iff.mp (G.gap i hi)).2 hf hl ?_ ?_
  · intro x _ y _ h
    split
    · exact h.1
    · exact h
  · exact fun _ _ _ _ h => h.2

variable [BorelSpace X]

/-- The entropy and dimension formula for a uniform lower radius. -/
theorem finite_formula (ht : Ergodic T μ) (hi : Continuous T.symm) (hmesh : HasMesh X)
    (hs : 0 < s) {ε : ℝ} (he : 0 < ε) (hρ : ∀ x, ε ≤ ρ x) :
    ∃ k : ℕ, ∃ a : X → Fin k → Bool, Measurable a ∧
      (∀ x y, a x = a y → dist x y < ε) ∧ Realized μ T a U q τ χ rank s :=
  G.sections.finite_formula ht hi hmesh hs he hρ

/-- The entropy and dimension formula with a countable observation
adapted to the prescribed radii. -/
theorem adaptive_formula (ht : Ergodic T μ) (hi : Continuous T.symm)
    {m : ℕ} {π : X → Fin m → ℝ} {K J L : ℝ≥0}
    (hT : LipschitzWith L T) (hπ : LipschitzWith K π) (hj : AntilipschitzWith J π)
    (hs : 0 < s) {c ψ : X → ℝ} (hc : Measurable c) (hn : ∀ x, 0 ≤ c x)
    (hd : ∃ D : ℝ, ∀ x, |c (T x) - c x| ≤ D) (hψ : Integrable ψ μ)
    (hlip : ∀ᵐ x ∂μ, ∀ y ∈ U, y ∈ leaf T s x →
      |c x - c y| ≤ Real.exp (ψ x) * dist x y)
    (hρ : ∀ x, (J:ℝ) / 2 ^ ⌊c x⌋₊ ≤ ρ x) :
    ∃ a : X → ℕ × (Fin m → ℤ), Measurable a ∧ BoundedBranches T a ∧
      (∀ x y, a x = a y → dist x y ≤ ρ x) ∧ Realized μ T a U q τ χ rank s :=
  G.sections.adaptive_formula ht hi hT hπ hj hs hc hn hd hψ hlip hρ

end PesinCharts
end LedrappierYoung.Recurrent
