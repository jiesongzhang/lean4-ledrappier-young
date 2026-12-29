import LedrappierYoung.ReferenceAC
import LedrappierYoung.WeightedFamily
import LedrappierYoung.NormalizeTransport
import LedrappierYoung.FastPartitionTest

/-!
# The entropy formula relative to leaf measures with a given Jacobian

Only the original measures and their geometric properties are inputs.
The probability kernel, its normalization and the logarithmic correction
are constructed from the backward Jacobian series.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set InvariantGraphs Filter
open SmoothDynamics.FastLeaves
open scoped ENNReal Topology

namespace LedrappierYoung

variable {X : Type} [MetricSpace X] [mX : MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X} {L : Label X} {J : X → ℝ}
    {V : @Kernel X X L.alg mX} [IsSFiniteKernel V]

/-- A family of measures on the atoms with forward log Jacobian J.
The change of variables concerns the next atom inside the current
one. Regularity of the unnormalized density is needed only almost
everywhere with respect to the given family. -/
structure JacobianFamily (μ : Measure X) (T : X ≃ᵐ X) (L : Label X)
    (V : @Kernel X X L.alg mX) [IsSFiniteKernel V] (J : X → ℝ) : Prop where
  measurable : Measurable J
  fibre : ∀ᵐ x ∂μ, ∀ᵐ y ∂V x, L.l y = L.l x
  change : ∀ᵐ x ∂μ, ∀ s : Set X, MeasurableSet s →
    V (T x) s = ∫⁻ y in T ⁻¹' s ∩ {y | L.l (T y) = L.l (T x)},
      ENNReal.ofReal (Real.exp (J y)) ∂V x
  distortion : ∀ᵐ x ∂μ, ∀ᵐ y ∂V x, Summable (logWeightSeries T J x y)
  mass : ∀ᵐ x ∂μ, weightedFamily T L V J x univ ≠ 0 ∧ weightedFamily T L V J x univ ≠ ∞

theorem JacobianFamily.reference (H : JacobianFamily μ T L V J) (ht : MeasurePreserving T μ μ)
    {χ : ℝ} (hL : FastPartition μ T.toEquiv χ L) :
    ∃ κ : @Kernel X X L.alg mX, IsMarkovKernel κ ∧ ReferenceLaw μ T L κ ∧
      (∀ᵐ x ∂μ, κ x ≪ V x ∧ V x ≪ κ x) ∧
      (∀ᵐ x ∂μ, κ x = (weightedFamily T L V J x univ)⁻¹ • weightedFamily T L V J x) ∧
      ∃ g : X → ℝ, Measurable g ∧ ∀ᵐ x ∂μ,
        Real.log ((κ x).real {y | L.l (T y) = L.l (T x)}) = -J x + g (T x) - g x := by
  let M := weightedFamily T L V J
  let g (x : X) := Real.log ((M x).real univ)
  have hg : Measurable g := (M.measurable_coe MeasurableSet.univ).ennreal_toReal.log
  obtain ⟨κ, hκ, hn⟩ := weightedFamily_normalize (L := L) H.measurable H.distortion H.mass
  have heq : ∀ᵐ x ∂μ, κ x ≪ V x ∧ V x ≪ κ x := by
    filter_upwards [H.mass, hn] with x hx hx'
    exact weightedFamily_equivalent (L := L) H.measurable hx.2 hx'
  have hfib : ∀ᵐ x ∂μ, ∀ᵐ y ∂κ x, L.l y = L.l x := by
    filter_upwards [heq, H.fibre] with x hx hy
    exact ae_iff.mpr (hx.1 (ae_iff.mp hy))
  have hnorm : ∀ᵐ x ∂μ, 0 < (κ x).real {y | L.l (T y) = L.l (T x)} ∧
      Real.log ((κ x).real {y | L.l (T y) = L.l (T x)}) = -J x + g (T x) - g x ∧
      ∀ s : Set X, MeasurableSet s → κ x (T ⁻¹' s ∩ {y | L.l (T y) = L.l (T x)}) =
        κ (T x) s * κ x {y | L.l (T y) = L.l (T x)} := by
    filter_upwards [H.mass, ht.quasiMeasurePreserving.ae H.mass, hn,
      ht.quasiMeasurePreserving.ae hn, H.change, H.distortion] with x hx htx hx' htx' hc hd
    apply normalize_transport (T := T) (J := J x) hx htx hx' htx'
    rw [weightedFamily_apply H.measurable, weightedFamily_apply H.measurable]
    exact weight_transport H.measurable (measurableSet_eq_fun
      (L.meas.comp T.measurable) measurable_const) hc hd
  refine ⟨κ, hκ, ⟨hfib, hnorm.mono fun _ hx => hx.1, hnorm.mono fun _ hx => hx.2.2, ?_⟩,
    heq, hn, g, hg, hnorm.mono fun _ hx => hx.2.1⟩
  obtain ⟨_, _, _, hb, _, hs, _⟩ := hL
  filter_upwards [hfib, hs] with x hx hx'
  obtain ⟨_, _, _, hleaf⟩ := hx'
  exact hx.mono fun y hy => dist_tendsto_zero (hleaf y hy.symm) hb.le

/-- Under the change-of-variables and distortion hypotheses, equality
is equivalent to absolute continuity. It also specifies the normalized
density on the entire atom. -/
theorem JacobianFamily.entropy_ac (H : JacobianFamily μ T L V J) (ht : Ergodic T μ)
    {χ h : ℝ} (hL : FastPartition μ T.toEquiv χ L)
    (hinc : L.alg ≤ MeasurableSpace.comap T L.alg)
    (hs : ConcreteEntropy.OneStep L.alg μ T h) (hJ : Integrable J μ) :
    h ≤ (∫ x, J x ∂μ) ∧
    (h = (∫ x, J x ∂μ) ↔ ∀ᵐ x ∂μ, L.law μ x ≪ V x) ∧
    (h = (∫ x, J x ∂μ) ↔ ∀ᵐ x ∂μ,
      L.law μ x = (weightedFamily T L V J x univ)⁻¹ • weightedFamily T L V J x) := by
  obtain ⟨κ, hκ, R, heq, hn, g, hg, hc⟩ := H.reference ht.toMeasurePreserving hL
  let : IsMarkovKernel κ := hκ
  obtain ⟨hle, hab, he⟩ := R.entropy_ac ht hinc hs hJ hg hc
  refine ⟨hle, hab.trans ⟨fun h => ?_, fun h => ?_⟩, he.trans ⟨fun h => ?_, fun h => ?_⟩⟩
  · filter_upwards [h, heq] with x hx hx' using hx.trans hx'.1
  · filter_upwards [h, heq] with x hx hx' using hx.trans hx'.2
  · filter_upwards [h, hn] with x hx hx' using hx.symm.trans hx'
  · filter_upwards [h, hn] with x hx hx' using hx'.trans hx.symm

end LedrappierYoung
