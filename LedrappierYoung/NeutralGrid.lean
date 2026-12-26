import LedrappierYoung.DelayedControl
import LedrappierYoung.RadiusGrid

/-!
# A past observation at a fixed neutral precision

The radius may depend on the width of the band around zero. At this
precision a dyadic grid keeps each past fibre within the chart of a
single measurable representative. The negative lower cutoff puts all
pairs on the required leaf, without contraction of the past fibre.
-/

open MeasureTheory Set Filter Metric SmoothDynamics.FastLeaves SmoothDynamics.Subordinate
open scoped NNReal

namespace LedrappierYoung.Recurrent

private theorem clip_log_jump {x y ζ : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : |Real.log x - Real.log y| ≤ ζ) :
    |Real.log (min x 1) - Real.log (min y 1)| ≤ ζ := by
  have clip (v : ℝ) (hv : 0 < v) : Real.log (min v 1) = min (Real.log v) 0 := by
    rcases le_total v 1 with ha | ha
    · rw [min_eq_left ha, min_eq_left (Real.log_nonpos hv.le ha)]
    · rw [min_eq_right ha, Real.log_one, min_eq_right (Real.log_nonneg ha)]
  rw [clip x hx, clip y hy]
  have hζ := (abs_nonneg _).trans h
  have hab := abs_le.mp h
  apply abs_le.mpr
  simp only [min_def]
  split_ifs <;> constructor <;> linarith

variable {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ X} {m : ℕ} {τ ε f ζ : ℝ}

/-- A neutral comparison on an invariant conull set for all pairs
with a common past under an observation of bounded branching. -/
theorem LocalControl.neutral_grid (H : LocalControl μ T m τ (-ε) ε f ζ)
    (ht : Ergodic T μ) (hi : Measurable T.symm) (hτ : τ < 0)
    {n : ℕ} {π : X → Fin n → ℝ} {K J L : ℝ≥0}
    (hT : LipschitzWith L T) (hπ : LipschitzWith K π) (hj : AntilipschitzWith J π) :
    ∃ (w : X → ℕ × (Fin n → ℤ)) (V : Set X), Measurable w ∧ BoundedBranches T w ∧
      MeasurableSet V ∧ (∀ᵐ x ∂μ, x ∈ V) ∧ (∀ x, T x ∈ V ↔ x ∈ V) ∧
      ControlAt T V (fun x y => past T w x = past T w y) m (-ε) ε f := by
  obtain ⟨Y, ρ, hY, hy, _, hm, hp, hδ, hc⟩ := H
  have hr : Measurable (fun x => min (ρ x) 1) := hm.min measurable_const
  obtain ⟨w, hw, hbr, hsmall⟩ := radius_grid (T := T) hT hπ hj hr
    (fun x => lt_min (hp x) zero_lt_one) (fun _ => min_le_right _ _)
    (fun x => clip_log_jump (hp _) (hp _) (hδ x))
  have hmesh (x y : X) (he : w x = w y) : dist x y ≤ ρ x :=
    (hsmall x y he).trans (min_le_left _ _)
  obtain ⟨z, hz, he, hzgood⟩ := past_representative hi hw hY hy
  let W := {x | z x ∈ Y ∧ past T w (z x) = past T w x}
  have hw' := measurable_past hi hw
  have hW : MeasurableSet W := (hz hY).inter (measurableSet_eq_fun (hw'.comp hz) hw')
  let S : X ≃ᵐ X := ⟨T, ht.measurable, hi⟩
  obtain ⟨V, hV, hv, hsub, hinv⟩ := invariant_core (T := T) ht.toMeasurePreserving
    (ht.toMeasurePreserving.symm S) hW hzgood
  have hgood (x : X) (hx : x ∈ V) : z x ∈ Y ∧ past T w (z x) = past T w x := hsub hx
  refine ⟨w, V, hw, hbr, hV, hv, hinv, ?_⟩
  refine hc V z (fun x y => past T w x = past T w y) hV hz
    (fun x hx => (hgood x hx).1) (fun x hx => tracks_of_past hmesh (hgood x hx).2)
    (fun x _ y _ h => he x y h) ?_
  intro x _ y _ _
  refine mem_iff_exp_bound.mpr ⟨0, hτ, diam (univ : Set X), diam_nonneg, ?_⟩
  refine Eventually.of_forall fun k => ?_
  rw [neg_zero, zero_mul, Real.exp_zero, mul_one]
  exact dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)

end LedrappierYoung.Recurrent
