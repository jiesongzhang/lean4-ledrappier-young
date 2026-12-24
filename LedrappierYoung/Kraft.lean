import LedrappierYoung.Blocks
import InvariantGraphs.Partitions

/-!
# Conditional Kraft bounds

Suppose that within each fibre the total weight of any finite choice of
distinct symbols is at most one. A weight may vary even within a symbol.
To bound the probability that the weight exceeds a multiple of the
conditional mass, pick one violating point per affected symbol. These
choices are made inside a single fibre and need no measurable selection.
-/

open MeasureTheory Filter Set InvariantGraphs
open SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalTower
open scoped ENNReal

namespace LedrappierYoung

variable {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]

private theorem kraft_fiber (L : Label X) (P : Block X) (w : X → ℝ)
    (hh : ∀ t : Finset X, (∀ x ∈ t, ∀ y ∈ t, L.l x = L.l y) →
      Set.InjOn P.read (t : Set X) → ∑ x ∈ t, w x ≤ 1)
    {C : ℝ} (hC : 0 < C) {x : X} (hx : ∀ᵐ y ∂law μ L.l x, L.l y = L.l x) :
    (law μ L.l x).real {y | C * P.mass L.l μ y < w y} ≤ 1 / C := by
  let E := {y | C * P.mass L.l μ y < w y}
  let F := {y | L.l y = L.l x}
  obtain ⟨s, hs, hbij⟩ := Set.exists_subset_bijOn (E ∩ F) P.read
  have hfin : s.Finite := Set.Finite.of_injOn hbij.mapsTo hbij.injOn (Set.toFinite _)
  have hlabel (y : X) (hy : y ∈ s) : L.l y = L.l x := (hs hy).2
  have hcover : E ≤ᵐ[law μ L.l x] ⋃ z ∈ hfin.toFinset, P.cell z := by
    filter_upwards [hx] with y hy hy'
    obtain ⟨z, hz, he⟩ := hbij.surjOn (show P.read y ∈ P.read '' (E ∩ F) from
      ⟨y, ⟨hy', hy⟩, rfl⟩)
    exact mem_iUnion₂.mpr ⟨z, hfin.mem_toFinset.mpr hz, he.symm⟩
  refine (le_div_iff₀' hC).mpr ?_
  calc
    _ ≤ C * (law μ L.l x).real (⋃ z ∈ hfin.toFinset, P.cell z) :=
      mul_le_mul_of_nonneg_left
        (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hcover)) hC.le
    _ ≤ C * ∑ z ∈ hfin.toFinset, (law μ L.l x).real (P.cell z) :=
      mul_le_mul_of_nonneg_left (measureReal_biUnion_finset_le _ _) hC.le
    _ = ∑ z ∈ hfin.toFinset, C * (law μ L.l x).real (P.cell z) := Finset.mul_sum ..
    _ ≤ ∑ z ∈ hfin.toFinset, w z := by
      refine Finset.sum_le_sum fun z hz => ?_
      have hz' := hfin.mem_toFinset.mp hz
      rw [← law_eq_of_label_eq (μ := μ) (hlabel z hz')]
      exact le_of_lt (hs hz').1
    _ ≤ 1 := by
      apply hh
      · intro y hy z hz
        exact (hlabel y (hfin.mem_toFinset.mp hy)).trans (hlabel z (hfin.mem_toFinset.mp hz)).symm
      · rw [hfin.coe_toFinset]
        exact hbij.injOn

/-- The exceptional probability is bounded independently of the alphabet.
The Kraft condition is imposed on every choice of representatives in a fibre. -/
theorem kraft_bound (L : Label X) (P : Block X) (w : X → ℝ) (hw : Measurable w)
    (hh : ∀ t : Finset X, (∀ x ∈ t, ∀ y ∈ t, L.l x = L.l y) →
      Set.InjOn P.read (t : Set X) → ∑ x ∈ t, w x ≤ 1)
    {C : ℝ} (hC : 0 < C) :
    μ.real {x | C * P.mass L.l μ x < w x} ≤ 1 / C := by
  let E := {x | C * P.mass L.l μ x < w x}
  have hm : Measurable (P.mass L.l μ) :=
    (LabelExperiment.ofCondExpKernel (μ := μ) L.le P.read P.meas).measurable
  have hE : MeasurableSet E := measurableSet_lt (hm.const_mul C) hw
  have h₀ := (one_div_pos.mpr hC).le
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ E) h₀).mp
  calc
    μ E = ∫⁻ x, L.law μ x E ∂μ := ((L.disintegration μ).total E hE).symm
    _ ≤ ∫⁻ _x, ENNReal.ofReal (1 / C) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_same_label (μ := μ) L.meas] with x hx
      exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top (law μ L.l x) E) h₀).mpr
        (kraft_fiber L P w hh hC hx)
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

/-- Almost surely, every sufficiently late weight is bounded by the observed
conditional mass times a quadratic factor. The labels, alphabets and weights
may all vary with time. -/
theorem ae_kraft (L : ℕ → Label X) (P : ℕ → Block X) (w : ℕ → X → ℝ)
    (hw : ∀ n, Measurable (w n))
    (hh : ∀ n, ∀ t : Finset X, (∀ x ∈ t, ∀ y ∈ t, (L n).l x = (L n).l y) →
      Set.InjOn (P n).read (t : Set X) → ∑ x ∈ t, w n x ≤ 1) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop, w n x ≤ ((n : ℝ) + 1)^2 * (P n).mass (L n).l μ x := by
  let bad (n : ℕ) := {x | ((n : ℝ) + 1)^2 * (P n).mass (L n).l μ x < w n x}
  have hs : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1)^2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  have hsum : (∑' n, μ (bad n)) ≠ ∞ := by
    refine ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (tsum_le_tsum fun n => ?_)
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ (bad n)) (by positivity)).mpr
      (kraft_bound (μ := μ) (L n) (P n) (w n) (hw n) (hh n) (by positivity))
  filter_upwards [ae_eventually_notMem hsum] with x hx
  exact hx.mono fun _ hn => le_of_not_gt hn

end LedrappierYoung
