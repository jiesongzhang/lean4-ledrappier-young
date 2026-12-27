import LedrappierYoung.SpectralDisks
import LedrappierYoung.ChartMidpoint
import LedrappierYoung.CompactBlock
import LedrappierYoung.TubeWindows

/-!
# A finite chord test on a compact regular block

Use the smallest positive exponent as the middle block. In backward
time both the fast and middle coordinates contract, while the slow
coordinate expands in its cone. The chart loss is chosen after these
rates, small enough to pay for both changes of coordinates.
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
/-- Center the chord comparison at a nonnegative rate strictly between
the slow band and the selected positive exponent. Only the reference
point is required to be regular. -/
theorem weighted_tube_windows [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure μ] (ht : Ergodic T μ)
    (hk : 1 ≤ K) (hK : ∀ x ∈ U, ‖A x‖ ≤ K ∧ ‖(A x)⁻¹‖ ≤ K)
    (P : AmbientCharts T.toEquiv U D p f B)
    (F : AmbientDerivative U f (fun x => mat (backwardGen A T x)) M α)
    (hu : 0 < u) (hs : u ≤ 1) (hball : ∀ x ∈ U, closedBall x u ⊆ D x)
    (i : Fin k) {ω : ℝ} (hω : 0 ≤ ω) (hχ : ω < lam i)
    (hfast : ∀ j < i, t < lam j) (hslow : ∀ j > i, lam j < τ)
    (hgap : lam i < t) (htau : τ < ω) (hζ : 0 < ζ) :
    ∃ (Z : Set X) (v s : ℝ) (N : ℕ), IsCompact Z ∧ 0 < μ Z ∧ 0 < v ∧ 0 < s ∧
      WeightedTubeWindows T.toEquiv Z v ζ s ω N := by
  obtain ⟨c, σ, l, b, ξ, ν, G, ⟨GS⟩, ⟨GW⟩, ⟨GV⟩, hf, hl, hsl, hν, hc, hder⟩ :=
    R.split_charts hk hK P F i hfast hslow
  obtain ⟨a, ha, ha'⟩ := exists_between hχ
  obtain ⟨a', hb, hb'⟩ := exists_between hgap
  obtain ⟨η, g, k₀, δ, ε, hmargin⟩ := MovingChart.band_rate_margins hν (htau.trans ha)
    ha' hb hb' hl
  have hg : 0 ≤ g := by linarith only [hmargin.gain, hmargin.loss_pos, hω, hχ, hgap]
  let s := min (a - ω) (ω - τ)
  have hs₀ : 0 < s := lt_min (sub_pos.mpr ha) (sub_pos.mpr htau)
  let θ := min (s / 8) (ζ / 3)
  have hθ : 0 < θ := lt_min (by positivity) (by positivity)
  obtain ⟨C, H⟩ := hc (θ / 2) (half_pos hθ)
  obtain ⟨Y, r, hY, h₁, h₂, h₃, hr, hp, hsmall, hcost, hj, hself, charts⟩ :=
    H.construct_domains hder ht.toMeasurePreserving (ht.toMeasurePreserving.symm T)
      R.set R.full R.inv GS GW GV hf hsl hmargin.band_pos hmargin.error_pos (half_lt_self hθ)
  obtain ⟨L, _, haL, hD, hdomain⟩ :=
    charts Y id Eq h₁ measurable_id (fun _ h => h) hself (fun _ _ _ _ h => h)
  have hA := haL g hg
  have hE := MovingChart.Estimates.of_derivative hmargin hD
  obtain ⟨hmρ, hpρ, huρ, hjρ⟩ := metricRadius_bounds P.size hu hr hp hsmall
    (fun x => (hj x).trans ((half_lt_self hθ).le.trans (min_le_right (s / 8) (ζ / 3))))
  obtain ⟨Z, v, J, hZ, hmZ, hz, hv, hJ, hvρ, hJC⟩ :=
    compact_block h₁ h₂ hmρ hpρ hA.distortion_meas
  have hB := zero_lt_one.trans_le P.size
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (eventually_mul_scale_lt (by positivity : 0 < 3 * B * J)
      (by linarith only [hs₀, show θ ≤ s / 8 from min_le_left _ _] : 3 * θ - s < -(s / 2)))
  refine ⟨Z, v, s / 2, N, hZ, hmZ, hv, half_pos hs₀, ?_⟩
  intro z hzz x y n hn hx hy
  have hprev : MapsTo T.symm Y Y := by
    intro w hw
    rw [← h₃, show T.toEquiv (T.symm w) = w from T.apply_symm_apply w]; exact hw
  have hinside (w : X) (j : ℕ)
      (hd : dist (T.symm^[j] z) (T.symm^[j] w) ≤ v * scale (-ζ) j) :
      T.symm^[j] w ∈ L.domain z j := by
    have hdist := (dist_comm _ _).le.trans (hd.trans
      ((mul_le_mul_of_nonneg_right (hvρ z hzz) (scale_pos _ _).le).trans
        (radius_past hpρ hjρ z j)))
    obtain ⟨hu', hv'⟩ := P.follows_at hball hs hY hp hcost huρ (hprev.iterate j (hz hzz)) hdist
    exact hdomain z (hz hzz) j _ hu' hv'
  have hmid := hA.weighted_midpoint hE (ω := ω) hs₀
    (by linarith only [show s ≤ a - ω from min_le_left _ _, hmargin.loss_pos])
    (by linarith only [show s ≤ ω - τ from min_le_right _ _, hmargin.loss_pos]) hθ.le
    (hz hzz) x y n (fun j hj => hinside _ j (hx j hj)) (fun j hj => hinside _ j (hy j hj))
  refine hmid.trans (mul_le_mul_of_nonneg_right ?_ (le_max_of_le_left dist_nonneg))
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hJC _ hzz) (by positivity)) (scale_pos _ _).le) (hN n hn).le

include R in
/-- The tube rate ζ can be arbitrarily small. The two comparison points
are unrestricted outside of the finite window, and need not be regular. -/
theorem tube_windows [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure μ] (ht : Ergodic T μ)
    (hk : 1 ≤ K) (hK : ∀ x ∈ U, ‖A x‖ ≤ K ∧ ‖(A x)⁻¹‖ ≤ K)
    (P : AmbientCharts T.toEquiv U D p f B)
    (F : AmbientDerivative U f (fun x => mat (backwardGen A T x)) M α)
    (hu : 0 < u) (hs : u ≤ 1) (hball : ∀ x ∈ U, closedBall x u ⊆ D x)
    (i : Fin k) (hχ : 0 < lam i)
    (hfast : ∀ j < i, t < lam j) (hslow : ∀ j > i, lam j < τ)
    (hgap : lam i < t) (htau : τ < 0) (hζ : 0 < ζ) :
    ∃ (Z : Set X) (v s : ℝ) (N : ℕ), IsCompact Z ∧ 0 < μ Z ∧ 0 < v ∧ 0 < s ∧
      TubeWindows T.toEquiv Z v ζ s N := by
  simpa only [weightedTubeWindows_zero] using
    R.weighted_tube_windows ht hk hK P F hu hs hball i le_rfl hχ hfast hslow hgap htau hζ

end LedrappierYoung.RegularSplitting
