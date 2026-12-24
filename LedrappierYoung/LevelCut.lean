import LedrappierYoung.GridCut
import LedrappierYoung.LeafClearance

/-!
# Integer levels from a real cost along fast leaves

A common shift gives clearance for all the past integer parts. Adding the
integer part of that shift and two compensates for both rounding errors,
even when the shifted cost is negative. The cost itself need not be integrable.
-/

open Filter MeasureTheory Set SmoothDynamics.FastLeaves SmoothDynamics.Subordinate

namespace LedrappierYoung.Recurrent

/-- Rounding after a shift gives an upper bound with error at most two. -/
private theorem shifted_round {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    a ≤ ((⌊a - t⌋ + ⌊t⌋ + 2).toNat : ℝ) ∧
    ((⌊a - t⌋ + ⌊t⌋ + 2).toNat : ℝ) ≤ a + 2 := by
  have hlo := Int.lt_floor_add_one (a - t)
  have ht := Int.lt_floor_add_one t
  have hn : 0 ≤ ⌊a - t⌋ + ⌊t⌋ + 2 := by
    apply (Int.cast_le (R := ℝ)).mp
    push_cast
    linarith
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hn]
  push_cast
  constructor <;> linarith [Int.floor_le (a - t), Int.floor_le t]

/-- A nonnegative cost with bounded jumps yields measurable integer levels
with bounded jumps and clearance along fast leaves. The logarithm of the
pointwise Lipschitz bound is the only integrability assumption. -/
theorem clear_levels {X : Type} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ X} {U : Set X}
    {τ : ℝ} {c ψ : X → ℝ} (hi : MeasurePreserving T.symm μ μ)
    (hu : ∀ x, T x ∈ U ↔ x ∈ U) (hτ : 0 < τ) (hc : Measurable c)
    (hn : ∀ x, 0 ≤ c x) (hd : ∃ D : ℝ, ∀ x, |c (T x) - c x| ≤ D)
    (hψ : Integrable ψ μ)
    (hlip : ∀ᵐ x ∂μ, ∀ y ∈ U, y ∈ leaf T τ x →
      |c x - c y| ≤ Real.exp (ψ x) * dist x y) :
    ∃ (k : X → ℕ) (d : ℕ), Measurable k ∧ (∀ x, c x ≤ k x ∧ (k x : ℝ) ≤ c x + 2) ∧
      (∀ x, k x ≤ k (T x) + d ∧ k (T x) ≤ k x + d) ∧ ClearPast μ T k U τ := by
  have hg : Measurable (fun x : X => fun _ : Fin 1 => c x) := Measurable.of_eval fun _ => hc
  obtain ⟨t, ht⟩ := grid_cut hi hg (half_pos hτ)
  let k (x : X) := (⌊c x - t⌋ + ⌊t⌋ + 2).toNat
  have hk : Measurable k :=
    (measurable_of_countable (fun z : ℤ => (z + ⌊t⌋ + 2).toNat)).comp (hc.sub_const t).floor
  have hb (x : X) : c x ≤ k x ∧ (k x : ℝ) ≤ c x + 2 := shifted_round (hn x) t
  obtain ⟨D, hD⟩ := hd
  obtain ⟨d, hd⟩ := exists_nat_gt (D + 2)
  refine ⟨k, d, hk, hb, ?_, ?_⟩
  · intro x
    constructor <;> apply (Nat.cast_le (α := ℝ)).mp <;> rw [Nat.cast_add] <;>
      linarith [hb x, hb (T x), abs_le.mp (hD x)]
  have hgood := ae_all_iff.mpr fun n : ℕ => (hi.iterate n).quasiMeasurePreserving.ae hlip
  filter_upwards [ht, hgood, ErgodicTheory.ae_tendsto_orbit_div_atTop_zero hi hψ]
    with x hcut hx hlim
  obtain ⟨C, hC, hgrid⟩ := hcut
  have hbound : BddAbove (range fun n : ℕ => ψ (T.symm^[n] x) - n * (τ / 2)) := by
    apply IsBoundedUnder.bddAbove_range
    refine ⟨0, eventually_map.mpr ?_⟩
    filter_upwards [hlim.eventually_lt_const (half_pos hτ), eventually_gt_atTop 0] with n hn hn'
    rw [inv_mul_lt_iff₀ (Nat.cast_pos.mpr hn')] at hn
    exact sub_nonpos.mpr hn.le
  obtain ⟨B, hB⟩ := hbound
  refine ⟨C * Real.exp (-B - 1), mul_pos hC (Real.exp_pos _), fun y hy hleaf hdist => ?_⟩
  have hreg (n : ℕ) : T.symm^[n] y ∈ U ∧ T.symm^[n] y ∈ leaf T τ (T.symm^[n] x) := by
    induction n with
    | zero => exact ⟨hy, hleaf⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ⟨(hu _).mp (by rw [T.apply_symm_apply]; exact ih.1), mem_symm_apply_iff.mpr ih.2⟩
  funext n
  refine congrArg (fun z : ℤ => (z + ⌊t⌋ + 2).toNat) (hgrid n 0 (c (T.symm^[n] y)) ?_)
  rw [abs_sub_comm]
  refine ((hx n _ (hreg n).1 (hreg n).2).trans
    (mul_le_mul_of_nonneg_left (hdist n) (Real.exp_pos _).le)).trans_lt ?_
  rw [mul_assoc C, mul_left_comm, scale, scale, ← Real.exp_add, ← Real.exp_add,
    mul_lt_mul_iff_of_pos_left hC, Real.exp_lt_exp]
  linarith only [hB (mem_range_self n)]

end LedrappierYoung.Recurrent
