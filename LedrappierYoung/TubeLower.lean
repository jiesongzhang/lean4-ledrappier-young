import LedrappierYoung.BackwardTube
import LedrappierYoung.CylinderReturns

/-!
# Lower volume estimates with endpoint losses

A measurable loss at the initial point may be unbounded. At the final
point the constant only needs to exist, since the tube measures
themselves are measurable functions of the centre.
-/

open MeasureTheory Set Filter InvariantGraphs SmoothDynamics.ConditionalCylinder
open scoped ENNReal

namespace LedrappierYoung

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X} {J : X → ℝ} {v δ h : ℝ}
    {m : ℕ} {B : Set X} {L : Label X}

def TubeLower (μ : Measure X) (T : X ≃ᵐ X) (v : ℝ) (m : ℕ) (J : X → ℝ) : Prop :=
  ∃ g : X → ℝ, Measurable g ∧ ∀ᵐ x ∂μ, ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ n : ℕ,
    let y := T.symm^[n] x
    evol (-C - g y - birkhoffSum T J n y) ≤ μH[(m : ℝ)] (pullTube T.toEquiv v δ n y)

omit [IsProbabilityMeasure μ] in
theorem TubeLower.on_block (H : TubeLower μ T v m J) (hJ : Measurable J)
    (hf : Continuous T) (hi : Continuous T.symm) (hm : 0 < m)
    (hb : MeasurableSet B) (hp : 0 < μ B) (hd : 0 < δ) :
    ∃ A : Set X, MeasurableSet A ∧ 0 < μ A ∧ A ⊆ B ∧ ∃ g : X → ℝ, ∀ y : X, ∀ n : ℕ,
      T^[n] y ∈ A → evol (-g y - birkhoffSum T J n y) ≤
        μH[(m : ℝ)] (pullTube T.toEquiv v δ n y) := by
  obtain ⟨g, hg, h⟩ := H
  let E (k : ℕ) := {x | ∀ n : ℕ, evol (-(k : ℝ) - g (T.symm^[n] x) -
    birkhoffSum T J n (T.symm^[n] x)) ≤ μH[(m : ℝ)] (pullTube T.toEquiv v δ n (T.symm^[n] x))}
  have he (k : ℕ) : MeasurableSet (E k) := by
    simp only [E, ofPred_forall]
    apply MeasurableSet.iInter
    intro n
    have hsum : Measurable (birkhoffSum T J n) := by
      have hT := T.measurable
      unfold birkhoffSum
      fun_prop
    have hsec : Measurable (fun y => μH[(m : ℝ)] (pullTube T.toEquiv v δ n y)) :=
      measurable_hausdorff_section (isClosed_pullTube (T := T.toEquiv) hf hi v δ n) hm
    have hn := T.symm.measurable.iterate n
    exact measurableSet_le
      ((measurable_const.sub (hg.comp hn)).sub (hsum.comp hn)).exp.ennreal_ofReal
      (hsec.comp hn)
  have hpos : ∃ k, 0 < μ (B ∩ E k) := by
    by_contra! hbad
    have hn := ae_all_iff.mpr fun k => measure_eq_zero_iff_ae_notMem.mp
      (nonpos_iff_eq_zero.mp (hbad k))
    apply hp.ne'
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [h, hn] with x hx hn' hxB
    obtain ⟨C, hC⟩ := hx δ hd
    obtain ⟨k, hk⟩ := exists_nat_gt C
    exact hn' k ⟨hxB, fun n => (evol_mono (sub_le_sub (sub_le_sub (neg_le_neg hk.le) le_rfl) le_rfl)).trans (hC n)⟩
  obtain ⟨k, hk⟩ := hpos
  refine ⟨B ∩ E k, hb.inter (he k), hk, inter_subset_left, fun y => (k : ℝ) + g y, ?_⟩
  intro y n hmem
  have hxy : T.symm^[n] (T^[n] y) = y := T.left_inv.iterate n y
  have hvol := hmem.2 n
  rw [hxy] at hvol
  rw [show -((k : ℝ) + g y) = -(k : ℝ) - g y by ring]
  exact hvol

theorem TubeLower.returns (H : TubeLower μ T v m J) (ht : Ergodic T μ)
    (hJ : Measurable J) (hint : Integrable J μ)
    (hf : Continuous T) (hi : Continuous T.symm) (hm : 0 < m)
    (hinc : L.alg ≤ MeasurableSpace.comap T L.alg) (hs : ConcreteEntropy.OneStep L.alg μ T h)
    (he : h = ∫ x, J x ∂μ) (hb : MeasurableSet B) (hp : 0 < μ B) (hd : 0 < δ) :
    ∀ᵐ y ∂μ, ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∃ᶠ n : ℕ in atTop, T^[n] y ∈ B ∧
      0 < L.law μ y (atom T L.l y n) ∧
      L.law μ y (atom T L.l y n) ≤ K * μH[(m : ℝ)] (pullTube T.toEquiv v δ n y) := by
  obtain ⟨A, ha, hpa, hsub, g, hg⟩ := H.on_block hJ hf hi hm hb hp hd
  filter_upwards [cylinder_returns ht hinc hs hint he ha hpa] with y hy
  obtain ⟨C, hC⟩ := hy
  refine ⟨evol (C + g y), ENNReal.ofReal_ne_top, hC.mono fun n hn =>
    ⟨hsub hn.1, hn.2.1, hn.2.2.trans ?_⟩⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hg y n hn.1) bot_le)
  rw [evol_mul, show C + g y + (-g y - birkhoffSum T J n y) = C - birkhoffSum T J n y by ring]

end LedrappierYoung
