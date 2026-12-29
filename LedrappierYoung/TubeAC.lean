import LedrappierYoung.PackingAC
import LedrappierYoung.UniformSubordination
import LedrappierYoung.TubeLower
import LedrappierYoung.GeometricVolume

/-!
# Entropy saturation implies absolute continuity by packing

At a typical endpoint a small backward tube forces equality of labels
on the regular set. Pull it back to a cylinder of the initial label.
Distinct cylinders in a stopping family give disjoint tubes, even off
the regular set. The finite tail sections localize the covering proof.
-/

open MeasureTheory ProbabilityTheory Filter Set InvariantGraphs
open SmoothDynamics.ConditionalCylinder SmoothDynamics.ConditionalPlaques
open SmoothDynamics.ConditionalTower
open scoped ENNReal

namespace LedrappierYoung

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X} {J : X → ℝ}
    {k m : ℕ} {lam : Fin k → ℝ} {i : Fin k} {L : Label X} {h : ℝ}

theorem ac_of_tube_lower (ht : Ergodic T μ) (hf : Continuous T) (hi : Continuous T.symm)
    (hJ : Measurable J) (hint : Integrable J μ) (hm : 0 < m)
    (hL : FastPartition μ T.toEquiv (lam i) L)
    (hinc : L.alg ≤ MeasurableSpace.comap T L.alg)
    (hs : ConcreteEntropy.OneStep L.alg μ T h) (he : h = ∫ x, J x ∂μ)
    (hgap : ∃ u, InGap lam i u)
    (hfin : ∀ w, InGap lam i w → ∀ᵐ x ∂μ, ∀ N,
      μH[(m : ℝ)] (Prod.mk x ⁻¹' tailSection T.toEquiv w N) ≠ ∞)
    (hlow : ∀ v, InGap lam i v → TubeLower μ T v m J) :
    ∀ᵐ x ∂μ, L.law μ x ≪ (μH[(m : ℝ)] : Measure X) := by
  have hp := ht.toMeasurePreserving
  have hleaf := hL.ae_mem_strongLeaf (hp.symm T) hi hinc
  obtain ⟨W, b, hW, _, hb, hloc, _⟩ := hL
  obtain ⟨u, hu⟩ := hgap
  obtain ⟨v, hv, hv'⟩ := exists_between (max_lt hb hu.2.1)
  obtain ⟨hbv, huv⟩ := max_lt_iff.mp hv
  have hg : InGap lam i v :=
    ⟨hu.1.trans huv, hv', fun l hl => (hu.2.2 l hl).trans huv⟩
  obtain ⟨Y, _, hY, _, _, hblock⟩ := hloc.uniform_block (T := T) hp hi hW hbv
  obtain ⟨B, δ, hmB, hpB, _, hd, hb'⟩ := hblock univ MeasurableSet.univ (by simp)
  have hret := (hlow v hg).returns ht hJ hint hf hi hm hinc hs he hmB hpB (half_pos hd)
  have hy := ae_all_iff.mpr fun n : ℕ => (hp.iterate n).quasiMeasurePreserving.ae hY
  let D := pullTube T.toEquiv v (δ/2)
  let good (n : ℕ) (y : X) := T^[n] y ∈ B ∧ ∀ j : ℕ, T^[j] y ∈ Y
  filter_upwards [hleaf, hfin u hu, ae_ae_condExpKernel L.le (hret.and hy),
    ae_same_label (μ := μ) L.meas] with x hx hx' hr hs'
  let : IsProbabilityMeasure (L.law μ x) := by unfold Label.law; infer_instance
  refine packing_ac (D := D) (good := good) (F := fun N => Prod.mk x ⁻¹' tailSection T.toEquiv u N)
    (a := fun n y => atom T L.l y n) (fun n y => measurableSet_atom T.measurable L.meas y n)
    (fun _ _ => rfl) ?_ ?_ (fun _ _ ho hy => pullTube_shrink hg.1 (half_pos hd) ho hy)
    hx' ?_ ?_
  · intro n l y z hnl hne
    apply disjoint_left.mpr
    intro w hw hw'
    have h' := SmoothDynamics.ConditionalCylinder.antitone hinc z hnl hw'
    exact hne (Eq.trans (Eq.symm h') hw)
  · intro n y
    exact measurable_prodMk_left (isClosed_pullTube (T := T.toEquiv) hf hi v (δ/2) n).measurableSet
  · intro n l y z hy' hz hnl hne
    exact pullTube_disjoint (T := T.toEquiv) (L := L) hg.1 hd hb' hy'.1 (hz.2 n) hnl hne
  · obtain ⟨N, hN⟩ := pullTube_tail (T := T.toEquiv) (x := x) huv hg.1 (half_pos hd)
    filter_upwards [hx, hr, hs'] with y hy' hyr hlabel
    obtain ⟨C, hC, hyC⟩ := hyr.1
    rw [L.constant μ y x hlabel] at hyC
    have htail := SmoothDynamics.FastLeaves.eventually_dist_lt (hy' v hg.1 hv')
      (R := scale (-v)) zero_lt_one (Eventually.of_forall fun n => by
        rw [one_mul]
        exact (congrArg Real.exp (mul_comm (-v) (n : ℝ))).le)
    obtain ⟨r, hr'⟩ := eventually_atTop.mp htail
    refine ⟨max N r, C, hC, hyC.mono fun n hn =>
      ⟨⟨hn.1, hyr.2⟩, hn.2.1, hn.2.2, hN r y (fun j hj => (hr' j hj).le) n⟩⟩

end LedrappierYoung
