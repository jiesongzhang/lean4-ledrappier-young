import ErgodicTheory.Krieger.SMB.BreimanTelescoping
import ErgodicTheory.Entropy.KolmogorovSinai.System
import Mathlib.Dynamics.Ergodic.Conservative
import Mathlib.MeasureTheory.Measure.Support

/-!
# Zero entropy from local forward stability

Poincaré recurrence for the product measure forces asymptotic pairs to be
diagonal almost everywhere. When a typical stable set contains a neighbourhood,
this gives positive point masses. The information of a name containing one
such point is bounded independently of its length.
-/

open MeasureTheory Metric Set Filter ErgodicTheory.Entropy ErgodicTheory.Krieger
open scoped Topology

namespace LedrappierYoung

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X}

/-- At an atom the Shannon–McMillan–Breiman information rate vanishes. -/
theorem ksEntropy_eq_zero_of_ae_atoms [StandardBorelSpace X] (ht : Ergodic T μ)
    (hat : ∀ᵐ x ∂μ, 0 < μ {x}) : ksEntropy μ T = 0 := by
  refine le_antisymm ?_ (ksEntropy_nonneg ht.toMeasurePreserving)
  apply iSup_le
  intro k
  apply iSup_le
  intro P
  obtain ⟨x, hx, hl⟩ := (hat.and (ae_tendsto_div_infoFun ht P)).exists
  have hu : Tendsto (fun n : ℕ => -Real.log (μ {x}).toReal / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply EReal.coe_nonpos.mpr
  apply le_of_tendsto_of_tendsto' hl hu
  intro n
  apply div_le_div_of_nonneg_right _ n.cast_nonneg
  apply neg_le_neg
  apply Real.log_le_log (ENNReal.toReal_pos hx.ne' (measure_ne_top _ _))
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono
    (singleton_subset_iff.mpr (mem_atomOf ht.toMeasurePreserving P n x)))

variable [MetricSpace X] [BorelSpace X] [CompactSpace X]

/-- Independent recurrent points cannot be asymptotic off the diagonal. -/
theorem ae_asymptotic_eq (ht : MeasurePreserving T μ μ) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂μ,
      Tendsto (fun n : ℕ => dist (T^[n] x) (T^[n] y)) atTop (𝓝 0) → x = y := by
  apply Measure.ae_ae_of_ae_prod (p := fun z : X × X =>
    Tendsto (fun n : ℕ => dist (T^[n] z.1) (T^[n] z.2)) atTop (𝓝 0) → z.1 = z.2)
  filter_upwards [(ht.prod ht).conservative.ae_frequently_mem_of_mem_nhds] with z hz hlim
  by_contra hne
  let r := dist z.1 z.2 / 2
  have hr : 0 < r := half_pos (dist_pos.mpr hne)
  have ho : IsOpen {w : X × X | r < dist w.1 w.2} :=
    isOpen_lt continuous_const (continuous_fst.dist continuous_snd)
  obtain ⟨n, hn, hn'⟩ := ((hz _ (ho.mem_nhds (show r < dist z.1 z.2 from
    half_lt_self (dist_pos.mpr hne)))).and_eventually (hlim.eventually (gt_mem_nhds hr))).exists
  rw [Prod.map_iterate] at hn
  exact (not_lt_of_ge (show r ≤ dist (T^[n] z.1) (T^[n] z.2) from le_of_lt hn)) hn'

/-- When almost every point attracts its neighbours along the forward
orbit, almost every point is an atom. No ergodicity is needed here. -/
theorem ae_atoms_of_stable (ht : MeasurePreserving T μ μ)
    (hs : ∀ᵐ x ∂μ, ∃ r : ℝ, 0 < r ∧ ∀ y ∈ ball x r,
      Tendsto (fun n : ℕ => dist (T^[n] x) (T^[n] y)) atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, 0 < μ {x} := by
  filter_upwards [hs, ae_asymptotic_eq ht, Measure.support_mem_ae] with x hx he hm
  obtain ⟨r, hr, h⟩ := hx
  have hp := (Measure.mem_support_iff_forall x).mp hm _ (ball_mem_nhds x hr)
  apply hp.trans_le
  apply measure_mono_ae
  filter_upwards [he] with y hy using fun hxy => mem_singleton_iff.mpr (hy (h y hxy)).symm

/-- An ergodic probability with locally attracting forward orbits has zero
Kolmogorov–Sinai entropy. The radius may depend on the centre. -/
theorem ksEntropy_eq_zero_of_stable (ht : Ergodic T μ)
    (hs : ∀ᵐ x ∂μ, ∃ r : ℝ, 0 < r ∧ ∀ y ∈ ball x r,
      Tendsto (fun n : ℕ => dist (T^[n] x) (T^[n] y)) atTop (𝓝 0)) :
    ksEntropy μ T = 0 :=
  ksEntropy_eq_zero_of_ae_atoms ht (ae_atoms_of_stable ht.toMeasurePreserving hs)

end LedrappierYoung
