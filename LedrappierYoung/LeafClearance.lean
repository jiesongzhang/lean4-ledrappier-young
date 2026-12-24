import LedrappierYoung.RecurrentCode

/-!
# Clearance along fast leaves

A pointwise radius of local constancy on a fast leaf can vary with the
centre. Integrability of its logarithm gives a single positive prefactor
for all past times at almost every centre.
-/

open Filter MeasureTheory Set InvariantGraphs
open SmoothDynamics.FastLeaves SmoothDynamics.Subordinate

namespace LedrappierYoung.Recurrent

variable {X I : Type} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ X} {a : X → I} {U : Set X} {τ : ℝ}

/-- On the regular part of a fast leaf, sufficient backward closeness
at the cutoff rate ensures agreement of the entire past. -/
def ClearPast (μ : Measure X) (T : X ≃ X) (a : X → I) (U : Set X) (τ : ℝ) : Prop :=
  ∀ᵐ x ∂μ, ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ U, y ∈ leaf T τ x →
    (∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] y) ≤ δ * scale (-τ) n) →
    past T a x = past T a y

/-- A one-step constancy radius `exp (-g x)` with integrable cost suffices
for clearance at every positive cutoff. -/
theorem clear_of_cost (hi : MeasurePreserving T.symm μ μ) (hu : ∀ᵐ x ∂μ, x ∈ U)
    (hinv : ∀ x, T x ∈ U ↔ x ∈ U) (hτ : 0 < τ) {g : X → ℝ} (hg : Integrable g μ)
    (h : ∀ᵐ x ∂μ, ∀ y ∈ U, y ∈ leaf T τ x → dist x y < Real.exp (-g x) → a x = a y) :
    ClearPast μ T a U τ := by
  have hgood := ae_all_iff.mpr fun n : ℕ =>
    (hi.iterate n).quasiMeasurePreserving.ae (hu.and h)
  filter_upwards [hgood, ErgodicTheory.ae_tendsto_orbit_div_atTop_zero hi hg] with x hx ht
  have hb : BddAbove (range fun n : ℕ => g (T.symm^[n] x) - n * τ) := by
    apply IsBoundedUnder.bddAbove_range
    refine ⟨0, eventually_map.mpr ?_⟩
    filter_upwards [ht.eventually_lt_const hτ, eventually_gt_atTop 0] with n hn hn'
    rw [inv_mul_lt_iff₀ (Nat.cast_pos.mpr hn')] at hn
    exact sub_nonpos.mpr hn.le
  obtain ⟨C, hC⟩ := hb
  refine ⟨Real.exp (-C - 1), Real.exp_pos _, fun y hy hleaf hd => ?_⟩
  have hreg (n : ℕ) : T.symm^[n] y ∈ U ∧ T.symm^[n] y ∈ leaf T τ (T.symm^[n] x) := by
    induction n with
    | zero => exact ⟨hy, hleaf⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ⟨(hinv _).mp (by rw [T.apply_symm_apply]; exact ih.1), mem_symm_apply_iff.mpr ih.2⟩
  funext n
  apply (hx n).2 _ (hreg n).1 (hreg n).2
  refine (hd n).trans_lt ?_
  rw [scale, ← Real.exp_add, Real.exp_lt_exp]
  linarith only [hC (mem_range_self n)]

variable [IsProbabilityMeasure μ]

/-- A finite observation of any prescribed mesh with clearance on an
arbitrary set of regular points. -/
theorem exists_clear [CompactSpace X] [BorelSpace X] {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ)
    (ht : MeasurePreserving T μ μ) (hi : MeasurePreserving T.symm μ μ) (U : Set X) :
    ∃ k : ℕ, ∃ a : X → Fin k → Bool, Measurable a ∧
      (∀ x y, a x = a y → dist x y < ε) ∧ ClearPast μ T a U τ := by
  have hρ := Real.exp_pos (-τ)
  have hlt := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hτ)
  obtain ⟨k, a, ha, hf, hc⟩ := SingleRate.both_times ht hi hε hρ hlt
    (pow_pos hρ) (summable_geometric_of_lt_one hρ.le hlt)
  refine ⟨k, a, ha, hf, ?_⟩
  filter_upwards [hc] with x hx
  obtain ⟨δ, hδ, h⟩ := hx.2
  refine ⟨δ / 2, half_pos hδ, fun y _ _ hd => ?_⟩
  funext n
  apply h n
  rw [← Real.exp_nat_mul]
  exact (hd n).trans_lt (mul_lt_mul_of_pos_right (half_lt_self hδ) (scale_pos _ _))

end LedrappierYoung.Recurrent
