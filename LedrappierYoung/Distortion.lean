import LedrappierYoung.Nonuniform
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# From one-step logarithmic errors to exact conditional dimension

On a backward-close plaque, the logarithm of the distance ratio differs from
the expansion observable by at most a common modulus of the initial distance.
If the backward images of plaques shrink uniformly, summing the error from the
end of each orbit segment gives a sublinear bound by Cesàro convergence.
Neither a Hölder exponent nor summability of the errors is needed.

A positive gap between the observable and the error at the plaque scale also
gives the required shrinking estimate. Both criteria are metric assumptions
on the original dynamics, before choosing a measurable partition.
-/

open MeasureTheory Filter Set ErgodicTheory.Entropy
open SmoothDynamics.GrowthTransport
open scoped Topology

namespace InvariantGraphs.Nonuniform

/-- Only the behavior at positive arguments matters. -/
structure Modulus (ω : ℝ → ℝ) : Prop where
  nonneg : ∀ t, 0 < t → 0 ≤ ω t
  mono : MonotoneOn ω (Ioi 0)
  small : Tendsto ω (𝓝[>] 0) (𝓝 0)

variable {X : Type} [MetricSpace X] {T : X ≃ X} {φ : X → ℝ}
    {ε : ℝ} {ω : ℝ → ℝ} {r : ℕ → ℝ} {x y : X}

/-- Control the log of the secant expansion only along the local unstable set. -/
def LogRatio (T : X ≃ X) (ε : ℝ) (φ : X → ℝ) (ω : ℝ → ℝ) (x : X) : Prop :=
  ∀ y ∈ plaque T ε x, x ≠ y →
    |Real.log (dist (T x) (T y) / dist x y) - φ x| ≤ ω (dist x y)

/-- A common upper bound on distances from the center in backward images
of a plaque. There is no linear dependence on the initial distance. -/
def BackwardBound (T : X ≃ X) (ε : ℝ) (r : ℕ → ℝ) (x : X) : Prop :=
  ∀ y ∈ plaque T ε x, ∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] y) ≤ r n

/-- The multiplicative distortion accumulated through time `n`. -/
noncomputable def loss (ω : ℝ → ℝ) (r : ℕ → ℝ) (n : ℕ) : ℝ :=
  Real.exp (∑ j ∈ Finset.range (n+1), ω (r j))

/-- Cesàro convergence suffices for subexponential distortion. -/
theorem loss_rate (hω : Modulus ω) (hr : Tendsto r atTop (𝓝[>] 0)) :
    HasRate (loss ω r) 0 := by
  have h : HasRate (fun n => Real.exp (∑ j ∈ Finset.range n, ω (r j))) 0 := by
    refine ⟨Eventually.of_forall fun _ => Real.exp_pos _, ?_⟩
    simpa only [Function.comp_apply, Real.log_exp] using (hω.small.comp hr).cesaro
  exact h.succ

section Relation

variable {R : X → X → Prop}

/-- Logarithmic one-step control along a general relation. -/
def PairRatio (T : X ≃ X) (R : X → X → Prop) (φ : X → ℝ) (ω : ℝ → ℝ) (x : X) : Prop :=
  ∀ y, R x y → x ≠ y →
    |Real.log (dist (T x) (T y) / dist x y) - φ x| ≤ ω (dist x y)

/-- Backward estimates for a general relation. -/
def PairBound (T : X ≃ X) (R : X → X → Prop) (r : ℕ → ℝ) (x : X) : Prop :=
  ∀ y, R x y → ∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] y) ≤ r n

variable (back : ∀ x y, R (T x) (T y) → R x y)
include back

omit [MetricSpace X] in
private theorem earlier (n : ℕ) (h : R (T^[n] x) (T^[n] y)) : R x y := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
    exact ih (back _ _ h)

private theorem first_error (n : ℕ) (hω : Modulus ω) (hr : ∀ i, 0 < r i)
    (hf : PairRatio T R φ ω x) (hxy : x ≠ y)
    (hb : PairBound T R r (T^[n] x))
      (hy : R (T^[n] x) (T^[n] y)) :
      |Real.log (dist (T x) (T y)) - Real.log (dist x y) - φ x| ≤ ω (r n) := by
    have he := hf y (earlier back n hy) hxy
    have hi : Function.LeftInverse T.symm T := T.symm_apply_apply
    have hd := hb _ hy n
    rw [hi.iterate n x, hi.iterate n y] at hd
    rw [Real.log_div (dist_pos.mpr (T.injective.ne hxy)).ne' (dist_pos.mpr hxy).ne'] at he
    exact he.trans (hω.mono (dist_pos.mpr hxy) (hr n) hd)

private theorem iterate_error (n : ℕ) (hω : Modulus ω) (hr : ∀ i, 0 < r i)
    (hf : ∀ j : ℕ, PairRatio T R φ ω (T^[j] x))
    (hb : PairBound T R r (T^[n] x)) (hxy : x ≠ y)
    (hy : R (T^[n] x) (T^[n] y)) :
    ∀ m : ℕ, m = n ∨ m = n+1 →
      |Real.log (dist (T^[m] x) (T^[m] y)) - Real.log (dist x y) -
        birkhoffSum T φ m x| ≤ ∑ j ∈ Finset.range (n+1), ω (r j) := by
  induction n generalizing x y with
  | zero =>
    rintro m (rfl | rfl)
    · simpa using hω.nonneg _ (hr 0)
    · simpa using first_error back 0 hω hr (hf 0) hxy hb hy
  | succ n ih =>
    have h₀ := first_error back (x := x) (n+1) hω hr (hf 0) hxy hb hy
    have hf' (j : ℕ) : PairRatio T R φ ω (T^[j] (T x)) := hf (j+1)
    have h' := ih hf' hb (T.injective.ne hxy) hy
    intro m hm
    obtain ⟨k, hk, rfl⟩ : ∃ k, (k = n ∨ k = n+1) ∧ m = k+1 := by
      rcases hm with rfl | rfl
      · exact ⟨n, Or.inl rfl, rfl⟩
      · exact ⟨n+1, Or.inr rfl, rfl⟩
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, birkhoffSum_succ_apply',
      Finset.sum_range_succ]
    exact (abs_le.mpr ⟨by linarith [(abs_le.mp (h' k hk)).1, (abs_le.mp h₀).1],
      by linarith [(abs_le.mp (h' k hk)).2, (abs_le.mp h₀).2]⟩)

variable [MeasurableSpace X] {μ : Measure X}

/-- Transfer a one-step modulus to the distortion condition on almost every
orbit. The end point at time `n+1` need not be close to the reference orbit. -/
theorem distortion_of_relation (hT : MeasurePreserving T μ μ) (hω : Modulus ω)
    (hr : ∀ n, 0 < r n) (hb : ∀ᵐ x ∂μ, PairBound T R r x)
    (hf : ∀ᵐ x ∂μ, PairRatio T R φ ω x) :
    ∀ᵐ x ∂μ, ∀ (n : ℕ) (y : X), R (T^[n] x) (T^[n] y) →
      dist x y ≤ loss ω r n * Real.exp (-birkhoffSum T φ n x) *
        dist (T^[n] x) (T^[n] y) ∧
      dist (T^[n+1] x) (T^[n+1] y) ≤ loss ω r (n+1) *
        Real.exp (birkhoffSum T φ (n+1) x) * dist x y := by
  filter_upwards [ae_all_iff.mpr fun n : ℕ => (hT.iterate n).quasiMeasurePreserving.ae hf,
    ae_all_iff.mpr fun n : ℕ => (hT.iterate n).quasiMeasurePreserving.ae hb] with x hx hbx
  intro n y hy
  by_cases hxy : x = y
  · subst y
    simp
  have h := iterate_error back n hω hr hx (hbx n) hxy hy
  have hpos (k : ℕ) := dist_pos.mpr ((T.injective.iterate k).ne hxy)
  simp only [loss, ← Real.exp_add]
  constructor
  · apply (Real.log_le_log_iff (dist_pos.mpr hxy) (mul_pos (Real.exp_pos _) (hpos n))).mp
    rw [Real.log_mul (Real.exp_pos _).ne' (hpos n).ne', Real.log_exp]
    linarith only [(abs_le.mp (h n (.inl rfl))).1]
  · apply (Real.log_le_log_iff (hpos (n+1))
      (mul_pos (Real.exp_pos _) (dist_pos.mpr hxy))).mp
    rw [Real.log_mul (Real.exp_pos _).ne' (dist_pos.mpr hxy).ne', Real.log_exp,
      Finset.sum_range_succ]
    linarith only [(abs_le.mp (h (n+1) (.inr rfl))).2, hω.nonneg _ (hr (n+1))]

end Relation

variable [MeasurableSpace X] {μ : Measure X}

/-- Transfer a one-step modulus to the distortion condition on almost every
orbit. The end point at time `n+1` need not be close to the reference orbit. -/
theorem distortion_of_modulus (hT : MeasurePreserving T μ μ) (hω : Modulus ω)
    (hr : ∀ n, 0 < r n) (hb : ∀ᵐ x ∂μ, BackwardBound T ε r x)
    (hf : ∀ᵐ x ∂μ, LogRatio T ε φ ω x) :
    ∀ᵐ x ∂μ, Distortion T ε φ (fun _ => 1) (loss ω r) x := by
  have h := distortion_of_relation (R := fun x y => y ∈ plaque T ε x)
    (fun x y h k => by
      simpa only [Function.iterate_succ_apply, T.symm_apply_apply] using h (k+1))
    hT hω hr hb (φ := φ) hf
  simpa only [Distortion, one_mul] using h

variable [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure μ]

/-- A one-rate formula with a common modulus for the log-ratio error and
a common shrinking bound on backward images. The observable may change sign. -/
theorem exists_exact_of_modulus (hT : Ergodic T μ) (hε : 0 < ε)
    (hφ : Integrable φ μ) (hχ : 0 < ∫ x, φ x ∂μ) (hω : Modulus ω)
    (hr : ∀ n, 0 < r n) (hr₀ : Tendsto r atTop (𝓝 0))
    (hb : ∀ᵐ x ∂μ, BackwardBound T ε r x)
    (hf : ∀ᵐ x ∂μ, LogRatio T ε φ ω x) :
    ∃ (L : Label X) (h : ℝ), (h : EReal) = ksEntropy μ T ∧
      ObservationData μ T L h ∧ Subordinate μ T ε (Real.exp (-(∫ x, φ x ∂μ) / 2)) L.l ∧
      ∀ᵐ x ∂μ, LedrappierYoung.Exact (L.law μ x) (h / ∫ z, φ z ∂μ) := by
  have hd := distortion_of_modulus hT.toMeasurePreserving hω hr hb hf
  have hrate := loss_rate hω (tendsto_nhdsWithin_iff.mpr ⟨hr₀, Eventually.of_forall hr⟩)
  exact exists_exact hT hε hφ hχ (fun _ => zero_lt_one) (integrable_const _)
    (fun _ => Real.exp_pos _) hrate hd
    (Real.exp_lt_exp.mpr (by linarith)) (Real.exp_lt_one_iff.mpr (by linarith))

omit [MeasurableSpace X] [CompactSpace X] [BorelSpace X] in
private theorem one_step_lower {c : ℝ} (hω : Modulus ω)
    (hc : c ≤ φ x) (hf : LogRatio T ε φ ω x) (hy : y ∈ plaque T ε x) :
    dist x y ≤ Real.exp (ω ε - c) * dist (T x) (T y) := by
  by_cases hxy : x = y
  · subst y
    simp
  have hd := dist_pos.mpr hxy
  have hd' := dist_pos.mpr (T.injective.ne hxy)
  have hs : dist x y < ε := hy 0
  have he := (hf y hy hxy).trans (hω.mono hd (hd.trans hs) hs.le)
  rw [Real.log_div hd'.ne' hd.ne'] at he
  apply (Real.log_le_log_iff hd (mul_pos (Real.exp_pos _) hd')).mp
  rw [Real.log_mul (Real.exp_pos _).ne' hd'.ne', Real.log_exp]
  linarith only [hc, (abs_le.mp he).1]

omit [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure μ] in
/-- Propagate one-step lower expansion along the entire backward history. -/
theorem backward_bound_of_expansion {c : ℝ} (hi : MeasurePreserving T.symm μ μ)
    (hω : Modulus ω) (hc : ∀ᵐ x ∂μ, c ≤ φ x) (hf : ∀ᵐ x ∂μ, LogRatio T ε φ ω x) :
    ∀ᵐ x ∂μ, BackwardBound T ε (fun n => ε * Real.exp (ω ε - c) ^ n) x := by
  filter_upwards [ae_all_iff.mpr fun n : ℕ =>
    (hi.iterate n).quasiMeasurePreserving.ae (hc.and hf)] with x hx
  intro y hy n
  change dist (T.symm^[n] x) (T.symm^[n] y) ≤ ε * Real.exp (ω ε - c) ^ n
  induction n with
  | zero =>
    rw [pow_zero, mul_one]
    exact (hy 0).le
  | succ n ih =>
    have hp : T.symm^[n+1] y ∈ plaque T ε (T.symm^[n+1] x) := by
      intro k
      simpa only [Function.iterate_add_apply] using hy (k+(n+1))
    have hl := one_step_lower hω (hx (n+1)).1 (hx (n+1)).2 hp
    have he (z : X) : T (T.symm^[n+1] z) = T.symm^[n] z := by
      rw [Function.iterate_succ_apply', T.apply_symm_apply]
    rw [he x, he y] at hl
    apply hl.trans
    rw [pow_succ', mul_left_comm]
    exact mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le

/-- **One-step criterion.** A gap at the scale of the plaque implies uniform
backward shrinking and positive average expansion. The entropy and dimension
use the actual mean expansion, with no loss from the coarse lower bound. -/
theorem exists_exact_of_expansion {c : ℝ} (hT : Ergodic T μ) (hε : 0 < ε)
    (hφ : Integrable φ μ) (hω : Modulus ω) (hgap : ω ε < c)
    (hc : ∀ᵐ x ∂μ, c ≤ φ x) (hf : ∀ᵐ x ∂μ, LogRatio T ε φ ω x) :
    ∃ (L : Label X) (h : ℝ), (h : EReal) = ksEntropy μ T ∧
      ObservationData μ T L h ∧ Subordinate μ T ε (Real.exp (-(∫ x, φ x ∂μ) / 2)) L.l ∧
      ∀ᵐ x ∂μ, LedrappierYoung.Exact (L.law μ x) (h / ∫ z, φ z ∂μ) := by
  have hχ : 0 < ∫ x, φ x ∂μ := by
    have hmean := integral_mono_ae (integrable_const c) hφ hc
    apply ((hω.nonneg _ hε).trans_lt hgap).trans_le
    simpa using hmean
  let e : X ≃ᵐ X := ⟨T, hT.measurable, GeometricBound.inverse_measurable hT.measurable⟩
  have hi : MeasurePreserving T.symm μ μ := MeasurePreserving.symm e hT.toMeasurePreserving
  have hb := backward_bound_of_expansion hi hω hc hf
  have hr := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (sub_neg.mpr hgap))
  apply exists_exact_of_modulus hT hε hφ hχ hω
    (fun n => mul_pos hε (pow_pos (Real.exp_pos _) n)) _ hb hf
  simpa using hr.const_mul ε

end InvariantGraphs.Nonuniform
