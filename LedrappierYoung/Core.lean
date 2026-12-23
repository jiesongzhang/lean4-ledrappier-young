import SmoothDynamicsErgodic.LedrappierYoung
import FactorSplit
import EntropyOrder

/-!
# The Ledrappier–Young formula for ergodic joinings at two uniform rates

The assumptions are metric conditions on the factors. We construct the two
subordinate, increasing and generating partitions. There is no assumption
on the relation between the two coordinates of the invariant probability.

Write h for the entropy of the joining and s for that of the slow marginal.
The partial entropies of the two partitions are h - s and h. Their conditional
dimensions are (h - s) / χ₁ and (h - s) / χ₁ + s / χ₂.

The argument treats a product map, not a general smooth cocycle. It avoids a
relative ball-mass hypothesis by estimating the probability of the rectangle
with fast and slow horizons in asymptotic ratio χ₂ / χ₁.
-/

open MeasureTheory Set ErgodicTheory.Entropy
open SmoothDynamics.Subordinate SmoothDynamics.TwoSpeed SmoothDynamics.LocalDimension
open InvariantGraphs.PartitionBridge

namespace InvariantGraphs.LedrappierYoung

section Fast
variable {Z I J : Type} [mZ : MeasurableSpace Z] [StandardBorelSpace Z]
    [MeasurableSpace I] [StandardBorelSpace I] [Fintype I]
    [MeasurableSpace J] [StandardBorelSpace J]
    {T : Z ≃ Z} {μ : Measure Z} [IsProbabilityMeasure μ] {p : Z → I} {b : I → J}

def fastLabel (ht : Measurable T) (hi : Measurable T.symm)
    (hp : Measurable p) (hb : Measurable b) : Label Z :=
  ⟨_, inferInstance, inferInstance, fast T p b, measurable_fast ht hi hp hb⟩

/-- Identifies the next-symbol cost with the supremum over all admissible
finite observations of the shifted fast label. -/
theorem fast_observation_on (ht : Measurable T) (hi : Measurable T.symm)
    (hp : Measurable p) (hb : Measurable b)
    {s : Set Z} (hs : MeasurableSet s) (hfull : ∀ᵐ x ∂μ, x ∈ s)
    (hgen : InjOn (fun x (n : ℕ) => past T p (T^[n] x)) s) :
    ObservationData μ T (fastLabel ht hi hp hb)
      (condEntropy μ (fastAlg T p b) (symbol μ (hp.comp ht)).cells) := by
  have h := fast_step T p b hb
  constructor
  · change fastAlg T p b ≤ (fastAlg T p b).comap T
    rw [h]
    exact le_sup_right
  · refine generating_of_injOn ht (measurable_fast ht hi hp hb)
      hs hfull ?_
    intro x hx y hy e
    exact hgen hx hy (funext fun n => congrArg Prod.fst (congrFun e n))
  · change ConcreteEntropy.OneStep (fastAlg T p b) μ T _
    apply step_of_partition (measurable_fast ht hi hp hb).comap_le (symbol μ (hp.comp ht))
    · rw [h, symbol_alg]; exact le_sup_left
    · rw [h, symbol_alg]; exact le_eventuallyMeasurableSpace

theorem fast_observation (ht : Measurable T) (hi : Measurable T.symm)
    (hp : Measurable p) (hb : Measurable b)
    (hgen : Function.Injective (fun x (n : ℕ) => past T p (T^[n] x))) :
    ObservationData μ T (fastLabel ht hi hp hb)
      (condEntropy μ (fastAlg T p b) (symbol μ (hp.comp ht)).cells) := by
  exact fast_observation_on ht hi hp hb MeasurableSet.univ
    (ae_of_all μ fun _ => mem_univ _) hgen.injOn

end Fast

section Product
variable {X Y : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {f : X ≃ X} {g : Y ≃ Y} {μ : Measure (X × Y)} [IsProbabilityMeasure μ]
    {ρf ρs εf εs : ℝ}

/-- The witnesses are the actual nested labels and the two finite entropies.
The two occurrences of KS entropy are exact equalities in EReal. -/
structure Formula (μ : Measure (X × Y)) [IsProbabilityMeasure μ] (f : X ≃ X) (g : Y ≃ Y)
    (εf εs ρf ρs : ℝ) (F U : Label (X × Y)) (h s : ℝ) : Prop where
  total : (h : EReal) = ksEntropy μ (f.prodCongr g)
  slow : (s : EReal) = ksEntropy (μ.map Prod.snd) g
  nested : U.alg ≤ F.alg
  fastObs : ObservationData μ (f.prodCongr g) F (h - s)
  fullObs : ObservationData μ (f.prodCongr g) U h
  fastSub : LocallySubordinate μ (f.prodCongr g) εf ρf F.l
  fullSub : LocallySubordinate μ (f.prodCongr g) (max εf εs) ρs U.l
  dimensions : ∀ᵐ x ∂μ,
    HasLocalDimension (F.law μ x) x ((h - s) / -Real.log ρf) ∧
    HasLocalDimension (U.law μ x) x ((h - s) / -Real.log ρf + s / -Real.log ρs)

/-- **Two-rate product theorem.** The only inputs are ergodicity,
the ordered contraction factors, and forward and backward metric estimates
on the two factors. No product assumption is made on μ. -/
theorem product (hT : Ergodic (f.prodCongr g) μ)
    (he : 0 < εf) (he' : 0 < εs) (hρ : 0 < ρf) (hsep : ρf < ρs) (hlt : ρs < 1)
    (hfwd : ∀ x y, ρf * dist (f x) (f y) ≤ dist x y)
    (hgwd : ∀ x y, ρs * dist (g x) (g y) ≤ dist x y)
    (hc : ContractsPast f εf ρf) (hd : ContractsPast g εs ρs) :
    ∃ F U h s, Formula μ f g εf εs ρf ρs F U h s := by
  have ht := hT.toMeasurePreserving
  have hi := GeometricBound.inverse_measurable ht.measurable
  obtain ⟨i, j, a, b, _, hb, hinjb, hp, hinj, hf, hu, k, hk, hθ, hfast, hfull⟩ :=
    ProductGeometry.exists_pair_fits ht he he' hρ hsep hlt hfwd hgwd hc hd
  let p := Prod.map a b
  let T := f.prodCongr g
  let h := pastEntropy μ ht.measurable hp
  let s := pastEntropy μ ht.measurable (measurable_snd.comp hp)
  let c := condEntropy μ (fastAlg T p Prod.snd) (symbol μ (hp.comp ht.measurable)).cells
  have heq : h = s + c := FactorSplit.past_eq_add ht hi hp measurable_snd
  have hh : h - s = c := by rw [heq, add_comm, add_sub_cancel_right]
  have obs := past_observation ht.measurable hi hp MeasurableSet.univ
    (ae_of_all μ fun _ => mem_univ _) hinj.injOn
  refine ⟨fastLabel ht.measurable hi hp measurable_snd, pastLabel T hi hp, h, s,
    (Terminal.terminal_observation ht hi hp obs).1, FactorSplit.past_snd_ks ht hp hb hinjb,
    past_le_fast T p Prod.snd, ?_, obs, hf, hu, ?_⟩
  · rw [hh]
    exact fast_observation ht.measurable hi hp measurable_snd hinj
  · have hf' := neg_pos.mpr (Real.log_neg hρ (hsep.trans hlt))
    have hs' := neg_pos.mpr (Real.log_neg (hρ.trans hsep) hlt)
    have H := SmoothDynamicsErgodic.two_rate hT hi hp measurable_snd hf' hs' hk hθ hfast hfull
    change ∀ᵐ x ∂μ,
      HasLocalDimension ((fastLabel ht.measurable hi hp measurable_snd).law μ x) x
        (c / -Real.log ρf) ∧
      HasLocalDimension ((pastLabel T hi hp).law μ x) x
        (c / -Real.log ρf + (h - c) / -Real.log ρs) at H
    rw [show h - c = s by rw [heq, add_sub_cancel_right]] at H
    rw [hh]
    exact H

variable {F U : Label (X × Y)} {h s : ℝ}

/-- In particular the transverse law is atomless if the slow factor has positive entropy. -/
theorem Formula.transverse (H : Formula μ f g εf εs ρf ρs F U h s)
    (hT : Ergodic (f.prodCongr g) μ) (hs : 0 < s) :
    ∀ᵐ x ∂μ, NullSingletonClass ((U.law μ x).map F.l) :=
  ObservationData.transverse_nullSingletonClass hT H.nested H.fastObs H.fullObs
    (sub_lt_self h hs)

end Product
end InvariantGraphs.LedrappierYoung
