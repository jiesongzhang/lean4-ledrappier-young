import LedrappierYoung.LocalGeometry
import LedrappierYoung.TemperedRadius
import LedrappierYoung.NormedCoordinate

/-!
# A measurable delay for entering a smaller tracking tube

The delay depends only on the reference point. Once the exponential
distance bound fits inside the tube, it fits at all later backward times.
No integrability of the delay is required.
-/

open MeasureTheory Set Filter SmoothDynamics.FastLeaves SmoothDynamics.Subordinate
open scoped Topology

namespace LedrappierYoung.Recurrent

variable {X I : Type} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ X} {w : X → I} {U Y : Set X} {ρ C : X → ℝ}
    {a b f s ζ τ χ σ : ℝ} {m : ℕ}

/-- Uniform backward contraction of the past fibre at each regular centre. -/
def PastDecay (μ : Measure X) (T : X ≃ X) (w : X → I) (s : ℝ) : Prop :=
  ∃ (U : Set X) (C : X → ℝ), MeasurableSet U ∧ (∀ᵐ x ∂μ, x ∈ U) ∧
    Measurable C ∧ (∀ x, 1 ≤ C x) ∧ ∀ x ∈ U, ∀ y, past T w x = past T w y →
      ∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] y) ≤ C x * scale (-s) n

/-- A coordinate theorem with an accuracy-dependent domain and radius. -/
def LocalControl (μ : Measure X) (T : X ≃ X) (m : ℕ) (τ a b f ζ : ℝ) : Prop :=
  ∃ (Y : Set X) (ρ : X → ℝ), MeasurableSet Y ∧ (∀ᵐ x ∂μ, x ∈ Y) ∧
    (∀ x, T x ∈ Y ↔ x ∈ Y) ∧ Measurable ρ ∧ (∀ x, 0 < ρ x) ∧
    (∀ x, |Real.log (ρ (T x)) - Real.log (ρ x)| ≤ ζ) ∧
    ∀ (Z : Set X) (z : X → X) (pairs : X → X → Prop), MeasurableSet Z →
      Measurable z → MapsTo z Z Y → (∀ x ∈ Z, Tracks T ρ (z x) x) →
      (∀ x ∈ Z, ∀ y ∈ Z, pairs x y → z x = z y) →
      (∀ x ∈ Z, ∀ y ∈ Z, pairs x y → y ∈ leaf T τ x) →
      ∃ (π : X → Fin m → ℝ) (L : X → ℝ), Measurable π ∧ (∀ x, ‖π x‖ ≤ 1) ∧
        Measurable L ∧ (∀ x, 1 ≤ L x) ∧
        ∀ x ∈ Z, ∀ y ∈ Z, pairs x y →
          BackwardControl T x y (dist (π x) (π y)) a b f (L x)

theorem tracking_delay (hs : ζ < s) (hm : Measurable ρ) (hp : ∀ x, 0 < ρ x)
    (hj : ∀ x, |Real.log (ρ (T x)) - Real.log (ρ x)| ≤ ζ)
    (hC : Measurable C) (hc : ∀ x, 1 ≤ C x) :
    ∃ N : X → ℕ, Measurable N ∧ ∀ z x,
      (∀ n : ℕ, dist (T.symm^[n] z) (T.symm^[n] x) ≤ C z * scale (-s) n) →
        Tracks T ρ (T.symm^[N z] z) (T.symm^[N z] x) := by
  let N (z : X) := ⌈(Real.log (C z) - Real.log (ρ z)) / (s - ζ)⌉₊
  refine ⟨N, Nat.measurable_ceil.comp (((Real.measurable_log.comp hC).sub
    (Real.measurable_log.comp hm)).div_const _), ?_⟩
  intro z x hx n
  simp only [← Function.iterate_add_apply]
  refine (hx _).trans (le_trans ?_ (radius_past hp hj z (n + N z)))
  have h₁ := zero_lt_one.trans_le (hc z)
  rw [← Real.log_le_log_iff (mul_pos h₁ (scale_pos _ _)) (mul_pos (hp _) (scale_pos _ _)),
    Real.log_mul h₁.ne' (scale_pos _ _).ne', Real.log_mul (hp _).ne' (scale_pos _ _).ne',
    scale, scale, Real.log_exp, Real.log_exp]
  have h₂ : Real.log (C z) - Real.log (ρ z) ≤ ↑(n + N z) * (s - ζ) := by
    apply (div_le_iff₀ (sub_pos.mpr hs)).mp
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_left _ _))
  linarith only [h₂]

omit [MeasurableSpace X] in
theorem leaf_shift {x y : X} (h : y ∈ leaf T τ x) (n : ℕ) :
    T.symm^[n] y ∈ leaf T τ (T.symm^[n] x) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', mem_symm_apply_iff]
    exact ih

end LedrappierYoung.Recurrent
