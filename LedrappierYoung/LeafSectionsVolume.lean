import LedrappierYoung.LeafGeometry
import LedrappierYoung.HausdorffKernel
import LedrappierYoung.PlaqueVolume
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Hausdorff measure of a whole strong leaf

The sections cut out by closed tail inequalities are compact. Moving
a whole tail section to one return with a fixed working radius proves
finiteness on each section, including all its nonregular points.
-/

noncomputable section

open MeasureTheory Filter Set Metric Manifold ProbabilityTheory SmoothDynamics.FastLeaves
open scoped Topology ENNReal NNReal

namespace LedrappierYoung

variable {X : Type} [MetricSpace X] {T : X ≃ X} {v : ℝ}

/-- No constraint is imposed on the first N backward iterates. -/
def tailSection (T : X ≃ X) (v : ℝ) (N : ℕ) : Set (X × X) :=
  {p | ∀ n ≥ N, dist (T.symm^[n] p.1) (T.symm^[n] p.2) ≤ scale (-v) n}

private def localSection (T : X ≃ X) (v r : ℝ) : Set (X × X) :=
  {p | dist p.1 p.2 ≤ r ∧ p ∈ tailSection T v 0}

theorem isClosed_tailSection (hi : Continuous T.symm) (v : ℝ) (N : ℕ) :
    IsClosed (tailSection T v N) := by
  simp only [tailSection, ofPred_forall]
  exact isClosed_iInter fun n => isClosed_iInter fun _ => isClosed_le
    (((hi.iterate n).comp continuous_fst).dist ((hi.iterate n).comp continuous_snd)) continuous_const

variable [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {m : ℕ} {K : ℝ≥0}

theorem finite_tail_sections (ht : MeasurePreserving T.symm μ μ)
    (hi : Continuous T.symm) (hT : LipschitzWith K T) (hv : 0 < v) (hm : 0 < m)
    (hlocal : ∀ᵐ x ∂μ, ∃ r : ℝ, 0 < r ∧
      μH[(m : ℝ)] {y | dist x y ≤ r ∧ ∀ n : ℕ,
        dist (T.symm^[n] x) (T.symm^[n] y) ≤ scale (-v) n} ≠ ∞) :
    ∀ᵐ x ∂μ, ∀ N, μH[(m : ℝ)] (Prod.mk x ⁻¹' tailSection T v N) ≠ ∞ := by
  let r (k : ℕ) := 1 / ((k : ℝ) + 1)
  let B (k : ℕ) := {x | μH[(m : ℝ)] (Prod.mk x ⁻¹' localSection T v (r k)) ≠ ∞}
  have hB (k : ℕ) : MeasurableSet (B k) := by
    have hc : IsClosed (localSection T v (r k)) :=
      (isClosed_le (continuous_fst.dist continuous_snd) continuous_const).inter
        (isClosed_tailSection hi v 0)
    exact (measurableSet_eq_fun (measurable_hausdorff_section hc hm) measurable_const).compl
  have hrec := ae_all_iff.mpr fun k =>
    ht.conservative.ae_mem_imp_frequently_image_mem (hB k).nullMeasurableSet
  filter_upwards [hlocal, hrec] with x hx hxrec N
  obtain ⟨s, hs, hfin⟩ := hx
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hs
  have hxB : x ∈ B k := by
    apply ne_top_of_le_ne_top hfin
    exact measure_mono fun y hy => ⟨hy.1.trans hk.le, fun n => hy.2 n (Nat.zero_le n)⟩
  have hev : ∀ᶠ j in atTop, scale (-v) j < r k := by
    have hpos : 0 < r k := by unfold r; positivity
    have hsmall := eventually_mul_scale_lt (inv_pos.mpr hpos) (neg_lt_zero.mpr hv)
    filter_upwards [hsmall] with j hj
    simpa only [scale, mul_zero, Real.exp_zero, inv_mul_lt_iff₀ hpos, mul_one] using hj
  obtain ⟨j, hj, hjr, hjN⟩ :=
    ((hxrec k hxB).and_eventually (hev.and (eventually_ge_atTop N))).exists
  let A := Prod.mk (T.symm^[j] x) ⁻¹' localSection T v (r k)
  have hsub : Prod.mk x ⁻¹' tailSection T v N ⊆ T^[j] '' A := by
    intro y hy
    refine ⟨T.symm^[j] y, ⟨(hy j hjN).trans hjr.le, ?_⟩, T.right_inv.iterate j y⟩
    intro n _
    change dist (T.symm^[n] (T.symm^[j] x)) (T.symm^[n] (T.symm^[j] y)) ≤ scale (-v) n
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
    refine (hy (n + j) (by omega)).trans (Real.exp_le_exp.mpr ?_)
    exact mul_le_mul_of_nonpos_right (Nat.cast_le.mpr (by omega : n ≤ n + j))
      (neg_nonpos.mpr hv.le)
  have hfin' : μH[(m : ℝ)] A ≠ ∞ := hj
  refine ne_top_of_le_ne_top ?_ ((measure_mono hsub).trans
    ((hT.iterate j).hausdorffMeasure_image_le (Nat.cast_nonneg m) A))
  exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (Nat.cast_nonneg m)
    ENNReal.coe_ne_top) hfin'

end LedrappierYoung
