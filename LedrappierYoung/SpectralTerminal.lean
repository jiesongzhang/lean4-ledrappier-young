import LedrappierYoung.TerminalDecay
import LedrappierYoung.SpectralDisks

/-!
# Terminal backward estimates in the ambient metric

At a positive exponent with a negative slow cutoff, every point tracking
a regular reference satisfies the backward estimate. Only the reference
needs to belong to the invariant conull set.
-/

open Metric SmoothDynamics.FastLeaves

open MeasureTheory Set Filter ErgodicTheory
open scoped Topology Matrix.Norms.L2Operator

namespace LedrappierYoung.RegularSplitting

variable {X : Type} [MeasurableSpace X] [MetricSpace X] {μ : Measure X}
    {d k : ℕ} {T : X ≃ᵐ X} {A : X → Matrix (Fin d) (Fin d) ℝ}
    {U : Set X} {lam : Fin k → ℝ} {rank : Finset (Fin k) → ℕ}
    {E : Fin k → X → Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    {K c σ : ℝ}

local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "mat" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)

variable (R : RegularSplitting μ T A U k lam E rank)

variable {D : X → Set X} {p : X → X → EuclideanSpace ℝ (Fin d)}
    {f : X → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {B M α τ a a' t ζ u : ℝ}

include R in
/-- A metric tracking radius and a measurable decay prefactor at the
last positive spectral band. Choosing a positive rate a gives contraction. -/
theorem terminal_decay [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure μ] (ht : Ergodic T μ)
    (hk : 1 ≤ K) (hK : ∀ x ∈ U, ‖A x‖ ≤ K ∧ ‖(A x)⁻¹‖ ≤ K)
    (P : AmbientCharts T.toEquiv U D p f B)
    (F : AmbientDerivative U f (fun x => mat (backwardGen A T x)) M α)
    (hu : 0 < u) (hs : u ≤ 1) (hball : ∀ x ∈ U, closedBall x u ⊆ D x)
    (i : Fin k) (hχ : 0 < lam i)
    (hfast : ∀ j < i, t < lam j) (hslow : ∀ j > i, lam j < τ)
    (ha : τ < a) (ha' : a < lam i) (hb : lam i < a') (hb' : a' < t) (hζ : 0 < ζ)
    (htau : τ < 0) :
    ∃ (Y : Set X) (ρ C : X → ℝ), Y ⊆ U ∧ MeasurableSet Y ∧ (∀ᵐ x ∂μ, x ∈ Y) ∧
      (∀ x, T x ∈ Y ↔ x ∈ Y) ∧ Measurable ρ ∧ (∀ x, 0 < ρ x) ∧ (∀ x, ρ x ≤ u) ∧
      (∀ x, |Real.log (ρ (T x)) - Real.log (ρ x)| ≤ ζ) ∧ Measurable C ∧
      (∀ x, 1 ≤ C x) ∧ ∀ x ∈ Y, ∀ y, Recurrent.Tracks T.toEquiv ρ x y → ∀ n : ℕ,
        dist (T.symm^[n] x) (T.symm^[n] y) ≤ C x * scale (-a) n := by
  obtain ⟨c, σ, l, b, ξ, ν, G, ⟨GS⟩, ⟨GW⟩, ⟨GV⟩, hf, hl, hsl, hν, hc, hder⟩ :=
    R.split_charts hk hK P F i hfast hslow
  obtain ⟨Y, r, C, hY, h₁, h₂, h₃, hr, hp, hsmall, hbound, hj, hC, hC₁, hdecay⟩ :=
    RawCharts.terminal_decay_variable hc hder ht.toMeasurePreserving
      (ht.toMeasurePreserving.symm T) R.set R.full R.inv GS GW GV hf hsl hν ha ha' hχ hb hb' hl
      (show 0 < ζ / 3 by positivity) htau
  obtain ⟨hmρ, hpρ, huρ, hjρ⟩ := metricRadius_bounds P.size hu hr hp hsmall hj
  refine ⟨Y, metricRadius u B r, C, hY, h₁, h₂, h₃, hmρ, hpρ, huρ, hjρ, hC, hC₁, ?_⟩
  intro x hx y hy
  exact hdecay x hx y (P.follows_of_tracks hball hs hY h₃ hp hbound huρ hx hy)

end LedrappierYoung.RegularSplitting
