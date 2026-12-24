import LedrappierYoung.MeasurableInverse

/-!
# Logarithmic cost of inverse coordinates

Testing on a countable dense set makes the operator norm measurable.
Right inverses transfer a bound in moving coordinates back to the original
space, where two opposite bounds control the change of the logarithmic cost.
-/

namespace LedrappierYoung

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {K : ℝ}

/-- A bound in coordinates transfers to a bound on the next inverse map.
The argument only uses right inverses of the two forward maps. -/
theorem map_cost {G G' : V →L[ℝ] E} {L : E →L[ℝ] V} {A : V →L[ℝ] V}
    (hk : 1 ≤ K) (hl : Function.RightInverse G L)
    (hb : ∀ p, ‖G' (A (L p))‖ ≤ K * ‖p‖)
    (B : V →L[ℝ] V) (hr : Function.RightInverse B A) (hc : ‖B‖ ≤ K) (v : V) :
    ‖G' v‖ ≤ (K * K) * ‖G‖ * ‖v‖ := by
  have h := hb (G (B v))
  rw [hl (B v), hr v] at h
  have hB := (B.le_opNorm v).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg v))
  have hG := (G.le_opNorm (B v)).trans (mul_le_mul_of_nonneg_left hB (norm_nonneg G))
  exact (h.trans (mul_le_mul_of_nonneg_left hG (zero_le_one.trans hk))).trans_eq (by ring)

private theorem log_cost_le {G H : V →L[ℝ] E} (hk : 1 ≤ K)
    (h : ∀ v, ‖G v‖ ≤ K * ‖H‖ * ‖v‖) :
    Real.log (max 1 ‖G‖) - Real.log (max 1 ‖H‖) ≤ Real.log K := by
  have hk₀ := zero_lt_one.trans_le hk
  have hle : max 1 ‖G‖ ≤ K * max 1 ‖H‖ :=
    max_le (one_le_mul_of_one_le_of_one_le hk (le_max_left _ _))
      ((G.opNorm_le_bound (by positivity) h).trans
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hk₀.le))
  have hl := Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _)) hle
  rw [Real.log_mul hk₀.ne' (zero_lt_one.trans_le (le_max_left _ _)).ne'] at hl
  exact sub_le_iff_le_add.mpr hl

variable {X : Type} [MeasurableSpace X] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace V] [FiniteDimensional ℝ V] {G : X → V →L[ℝ] E}

/-- Joint measurability of evaluation suffices for measurability of the operator norm. -/
theorem measurable_opNorm_of_eval (hm : Measurable fun p : X × V => G p.1 p.2) :
    Measurable fun x => ‖G x‖ := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq V
  apply measurable_of_Iic
  intro t
  have he : (fun x => ‖G x‖) ⁻¹' Set.Iic t =
      {x | 0 ≤ t ∧ ∀ n, ‖G x (d n)‖ ≤ t * ‖d n‖} := by
    ext x
    change ‖G x‖ ≤ t ↔ _
    constructor
    · intro h
      exact ⟨(norm_nonneg _).trans h, fun n =>
        ((G x).le_opNorm (d n)).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))⟩
    · rintro ⟨ht, h⟩
      refine (G x).opNorm_le_bound ht fun v => hd.induction_on v ?_ h
      exact isClosed_le (G x).continuous.norm (continuous_const.mul continuous_norm)
  rw [he, Set.ofPred_and, Set.ofPred_forall]
  exact (MeasurableSet.const _).inter (MeasurableSet.iInter fun n =>
    measurableSet_le (hm.comp (measurable_id.prodMk (measurable_const (a := d n)))).norm
      measurable_const)

/-- Two-sided operator estimates give a measurable cost with logarithmic
jumps bounded by `log K` on the specified set. -/
theorem inverse_cost {U : Set X} {T : X ≃ X}
    (hm : Measurable fun p : X × V => G p.1 p.2) (hk : 1 ≤ K)
    (hi : ∀ x ∈ U, ∀ v, ‖G (T.symm x) v‖ ≤ K * ‖G x‖ * ‖v‖)
    (hj : ∀ x ∈ U, ∀ v, ‖G x v‖ ≤ K * ‖G (T.symm x)‖ * ‖v‖) :
    Measurable (fun x => max 1 ‖G x‖) ∧ ∀ x ∈ U,
      |Real.log (max 1 ‖G (T.symm x)‖) - Real.log (max 1 ‖G x‖)| ≤ Real.log K :=
  ⟨measurable_const.max (measurable_opNorm_of_eval hm), fun x hx =>
    abs_sub_le_iff.mpr ⟨log_cost_le hk (hi x hx), log_cost_le hk (hj x hx)⟩⟩

end LedrappierYoung
