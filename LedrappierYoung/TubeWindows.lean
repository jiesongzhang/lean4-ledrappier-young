import LedrappierYoung.Slack

/-!
# Finite orbit tests on a compact block

The reference belongs to the block. The two comparison points need
only shadow it during the indicated finite stretch of backward time.
-/

namespace LedrappierYoung

variable {X : Type} [MetricSpace X]

/-- At the midpoint of each sufficiently long window the chord is
exponentially small compared to the larger endpoint chord. -/
def TubeWindows (T : X ≃ X) (K : Set X) (r t a : ℝ) (N : ℕ) : Prop :=
  ∀ z ∈ K, ∀ x y, ∀ l : ℕ, N ≤ l →
    (∀ i : ℕ, i ≤ 2*l → dist (T.symm^[i] z) (T.symm^[i] x) ≤ r * scale (-t) i) →
    (∀ i : ℕ, i ≤ 2*l → dist (T.symm^[i] z) (T.symm^[i] y) ≤ r * scale (-t) i) →
    dist (T.symm^[l] x) (T.symm^[l] y) ≤ scale (-a) l *
      max (dist x y) (dist (T.symm^[2*l] x) (T.symm^[2*l] y))

/-- The same comparison for chords weighted by `exp (ω i)` at time
`i`. It permits slower directions with exponents in `[0,ω)`. -/
def WeightedTubeWindows (T : X ≃ X) (K : Set X) (r t a ω : ℝ) (N : ℕ) : Prop :=
  ∀ z ∈ K, ∀ x y, ∀ l : ℕ, N ≤ l →
    (∀ i : ℕ, i ≤ 2*l → dist (T.symm^[i] z) (T.symm^[i] x) ≤ r * scale (-t) i) →
    (∀ i : ℕ, i ≤ 2*l → dist (T.symm^[i] z) (T.symm^[i] y) ≤ r * scale (-t) i) →
    scale ω l * dist (T.symm^[l] x) (T.symm^[l] y) ≤ scale (-a) l *
      max (dist x y) (scale ω (2*l) * dist (T.symm^[2*l] x) (T.symm^[2*l] y))

theorem weightedTubeWindows_zero {T : X ≃ X} {K : Set X} {r t a : ℝ} {N : ℕ} :
    WeightedTubeWindows T K r t a 0 N ↔ TubeWindows T K r t a N := by
  simp only [WeightedTubeWindows, TubeWindows, scale, mul_zero, Real.exp_zero, one_mul]

end LedrappierYoung
