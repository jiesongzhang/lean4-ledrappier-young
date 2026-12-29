import Information
import PartialEntropy
import LedrappierYoung.IntegrableCoboundary
import SmoothDynamics.ConditionalCylinder
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Partial entropy under positive conditional overlap

For two increasing labels, write p and q for the conditional mass of
each atom in the other. The two one-step information functions differ
by a coboundary with transfer function log p - log q. Only the one-step
information functions must be integrable. No generating hypothesis or
ergodicity is needed.
-/

noncomputable section

open MeasureTheory MeasurableSpace Set InvariantGraphs ErgodicTheory.Entropy
open SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalTower
open SmoothDynamics.ConditionalTransport

namespace LedrappierYoung

variable {X : Type} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : X → X} {L M J : Label X} {h k : ℝ}

private def overlapMass (μ : Measure X) [IsProbabilityMeasure μ] (L M : Label X) (x : X) :=
  (L.law μ x).real {y | M.l y = M.l x}

private def stepMass (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X) (L : Label X)
    (x : X) := (L.law μ x).real {y | L.l (T y) = L.l (T x)}

private theorem step_information (ht : Measurable T)
    (hs : ConcreteEntropy.OneStep L.alg μ T h) :
    (∀ᵐ x ∂μ, 0 < stepMass μ T L x) ∧
    Integrable (fun x => Real.log (stepMass μ T L x)) μ ∧
    (∫ x, Real.log (stepMass μ T L x) ∂μ) = -h :=
  hs.information L.le (L.meas.comp ht) MeasurableSpace.comap_comp.symm

/-- Compute the mass of the next joint atom in two ways. First restrict
to the next L-atom and transport its law by T. Alternatively restrict
to the present joint atom. -/
private theorem joint_step (ht : MeasurePreserving T μ μ)
    (hL : L.alg ≤ L.alg.comap T) (hM : M.alg ≤ M.alg.comap T)
    (href : L.alg ≤ J.alg)
    (hJ : ∀ x y, J.l x = J.l y ↔ L.l x = L.l y ∧ M.l x = M.l y) :
    ∀ᵐ x ∂μ, stepMass μ T L x * overlapMass μ L M (T x) =
      overlapMass μ L M x * stepMass μ T J x := by
  have hp : ∀ᵐ x ∂μ, overlapMass μ L J x = overlapMass μ L M x := by
    filter_upwards [ae_same_label (μ := μ) L.meas] with x hx
    unfold overlapMass
    apply measureReal_congr
    filter_upwards [hx] with y hy
    exact (hJ y x).trans (and_iff_right hy)
  have hi : L.alg ≤ L.space.comap (L.l ∘ T) := by
    rw [← MeasurableSpace.comap_comp]
    exact hL
  filter_upwards [ae_real_inter_fiber (μ := μ) (L.meas.comp ht.measurable) hi,
    ae_real_inter_fiber (μ := μ) J.meas href, ae_map_law ht L.meas,
    hp, ht.quasiMeasurePreserving.ae hp] with x hl hj hm hx htx
  let U := {z | J.l z = J.l (T x)}
  let E := T ⁻¹' U
  have hU : MeasurableSet U := measurableSet_eq_fun J.meas measurable_const
  have hE : MeasurableSet E := ht.measurable hU
  have hnext : E ⊆ {z | (L.l ∘ T) z = (L.l ∘ T) x} :=
    fun z hz => ((hJ (T z) (T x)).mp hz).1
  have hnow : E ⊆ {z | J.l z = J.l x} := by
    intro z hz
    obtain ⟨ha, hb⟩ := (hJ (T z) (T x)).mp hz
    exact (hJ z x).mpr
      ⟨SmoothDynamics.ConditionalCylinder.antitone hL x (Nat.zero_le 1) ha,
        SmoothDynamics.ConditionalCylinder.antitone hM x (Nat.zero_le 1) hb⟩
  have hpush : (law μ (L.l ∘ T) x).real E = overlapMass μ L J (T x) := by
    change _ = (law μ L.l (T x)).real U
    rw [← hm, map_measureReal_apply ht.measurable hU]
  specialize hl E hE
  specialize hj E hE
  rw [inter_eq_left.mpr hnext, hpush] at hl
  rw [inter_eq_left.mpr hnow] at hj
  rw [← hx, ← htx]
  exact hl.symm.trans hj

/-- Mutual positive conditional mass identifies the one-step entropies
of increasing labels even when neither label generates. -/
theorem oneStep_eq_of_overlap (ht : MeasurePreserving T μ μ)
    (hL : L.alg ≤ L.alg.comap T) (hM : M.alg ≤ M.alg.comap T)
    (hsL : ConcreteEntropy.OneStep L.alg μ T h) (hsM : ConcreteEntropy.OneStep M.alg μ T k)
    (hp : ∀ᵐ x ∂μ, 0 < (L.law μ x).real {y | M.l y = M.l x})
    (hq : ∀ᵐ x ∂μ, 0 < (M.law μ x).real {y | L.l y = L.l x}) : h = k := by
  let J : Label X := ⟨L.Y × M.Y, inferInstance, inferInstance,
    fun x => (L.l x, M.l x), L.meas.prodMk M.meas⟩
  have halg : J.alg = L.alg ⊔ M.alg := MeasurableSpace.comap_prodMk L.l M.l
  have hJ (x y) : J.l x = J.l y ↔ L.l x = L.l y ∧ M.l x = M.l y :=
    ⟨Prod.mk.inj, fun h => Prod.ext h.1 h.2⟩
  have h₁ := joint_step (L := L) (M := M) (J := J) ht hL hM (by rw [halg]; exact le_sup_left) hJ
  have h₂ := joint_step (L := M) (M := L) (J := J) ht hM hL (by rw [halg]; exact le_sup_right)
    (fun x y => (hJ x y).trans and_comm)
  obtain ⟨hLpos, hLi, hLe⟩ := step_information (L := L) ht.measurable hsL
  obtain ⟨hMpos, hMi, hMe⟩ := step_information (L := M) ht.measurable hsM
  let g (x : X) := Real.log (overlapMass μ M L x) - Real.log (overlapMass μ L M x)
  have hg : Measurable g :=
    (M.exp μ L).measurable.log.sub (L.exp μ M).measurable.log
  change ∀ᵐ x ∂μ, 0 < overlapMass μ L M x at hp
  change ∀ᵐ x ∂μ, 0 < overlapMass μ M L x at hq
  have hc : ∀ᵐ x ∂μ, Real.log (stepMass μ T L x) - Real.log (stepMass μ T M x) =
      g (T x) - g x := by
    filter_upwards [h₁, h₂, hLpos, hMpos, hp, hq, ht.quasiMeasurePreserving.ae hp,
      ht.quasiMeasurePreserving.ae hq] with x h₁x h₂x ha hb hp₀ hq₀ hp₁ hq₁
    have hj : 0 < stepMass μ T J x :=
      pos_of_mul_pos_right ((mul_pos ha hp₁).trans_eq h₁x) hp₀.le
    have hfirst := congrArg Real.log h₁x
    have hsecond := congrArg Real.log h₂x
    rw [Real.log_mul ha.ne' hp₁.ne', Real.log_mul hp₀.ne' hj.ne'] at hfirst
    rw [Real.log_mul hb.ne' hq₁.ne', Real.log_mul hq₀.ne' hj.ne'] at hsecond
    unfold g
    linarith only [hfirst, hsecond]
  have hz := integral_zero_of_measurable_coboundary ht (hLi.sub' hMi) hg hc
  rw [integral_sub hLi hMi, hLe, hMe] at hz
  linarith only [hz]

/-- A finite KS bound supplies the two one-step suprema. -/
theorem partialEntropy_eq_of_overlap (ht : MeasurePreserving T μ μ)
    (hfin : ksEntropy μ T ≠ ⊤)
    (hL : L.alg ≤ L.alg.comap T) (hM : M.alg ≤ M.alg.comap T)
    (hp : ∀ᵐ x ∂μ, 0 < (L.law μ x).real {y | M.l y = M.l x})
    (hq : ∀ᵐ x ∂μ, 0 < (M.law μ x).real {y | L.l y = L.l x}) :
    PartialEntropy.value L.alg μ T = PartialEntropy.value M.alg μ T :=
  oneStep_eq_of_overlap (L := L) (M := M) ht hL hM
    (PartialEntropy.oneStep_value L.le hL ht hfin)
    (PartialEntropy.oneStep_value M.le hM ht hfin) hp hq

end LedrappierYoung
