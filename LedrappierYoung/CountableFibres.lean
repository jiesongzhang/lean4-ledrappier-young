import LedrappierYoung.PastEndpoint

/-!
# Countable refinements of conditional measures

The countable set of labels may vary with the coarse atom. The proof
uses this set only after fixing a conditional law. Measurability is
needed only for the mass of the fibre through the observed point.
-/

open MeasureTheory Set Filter InvariantGraphs
open SmoothDynamics.ConditionalTower SmoothDynamics.ConditionalPlaques

namespace LedrappierYoung

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [CompactSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {L M : Label X} {Y : Set X}

/-- Almost every point lies in a fibre of positive conditional mass
if only countably many labels occur on its coarse atom, up to a
common exceptional set. This does not require global refinement. -/
theorem positive_of_countable_fibres (hY : ∀ᵐ x ∂μ, x ∈ Y)
    (hc : ∀ᵐ x ∂μ, (M.l '' {y | y ∈ Y ∧ L.l y = L.l x}).Countable) :
    ∀ᵐ x ∂μ, 0 < (L.law μ x).real {y | M.l y = M.l x} := by
  let B := {x | (L.law μ x).real {y | M.l y = M.l x} = 0}
  have hm : Measurable (fun x => (L.law μ x).real {y | M.l y = M.l x}) :=
    (L.exp μ M).measurable
  have hB : MeasurableSet B := measurableSet_eq_fun hm measurable_const
  filter_upwards [hc, ae_ae_condExpKernel L.le hY, ae_same_label (μ := μ) L.meas,
    ae_pos_on_set (μ := μ) L.le hB] with x hx hfull hsame hpos
  let : IsProbabilityMeasure (L.law μ x) := by unfold Label.law; infer_instance
  have havoid : ∀ᵐ y ∂L.law μ x, ∀ a ∈ M.l '' {z | z ∈ Y ∧ L.l z = L.l x},
      (L.law μ x).real {z | M.l z = a} = 0 → M.l y ≠ a := by
    refine (ae_ball_iff hx).mpr ?_
    intro a _
    by_cases ha : (L.law μ x).real {z | M.l z = a} = 0
    · have hz : L.law μ x {z | M.l z = a} = 0 := by
        rwa [← measureReal_eq_zero_iff]
      exact (measure_eq_zero_iff_ae_notMem.mp hz).mono fun _ hy _ => hy
    · exact ae_of_all _ fun _ h => (ha h).elim
  have hnull : L.law μ x B = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [havoid, hfull, hsame] with y hy hyY he
    intro h
    change (L.law μ y).real {z | M.l z = M.l y} = 0 at h
    rw [L.constant μ y x he] at h
    exact hy (M.l y) ⟨y, ⟨hyY, he⟩, rfl⟩ h rfl
  exact lt_of_le_of_ne measureReal_nonneg fun h => (hpos h.symm).ne' hnull

/-- A countable refinement has a conditional law dominated by the
coarser law up to a finite factor depending on the centre. -/
theorem domination_of_countable_fibres (hY : ∀ᵐ x ∂μ, x ∈ Y)
    (hc : ∀ᵐ x ∂μ, (M.l '' {y | y ∈ Y ∧ L.l y = L.l x}).Countable)
    (href : ∀ x y, M.l x = M.l y → L.l x = L.l y) :
    ∀ᵐ x ∂μ, ∃ c : ℝ, 0 < c ∧ ∀ s : Set X, MeasurableSet s →
      c * (M.law μ x).real s ≤ (L.law μ x).real s := by
  have hchain := ae_real_inter_fiber (μ := μ) M.meas (Fast.algebra_le L.meas M.meas href)
  filter_upwards [positive_of_countable_fibres (L := L) (M := M) hY hc, hchain] with x hx hres
  refine ⟨_, hx, fun s hs => ?_⟩
  exact (hres s hs).symm.le.trans (measureReal_mono inter_subset_left)

end LedrappierYoung
