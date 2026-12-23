import LedrappierYoung.ManyRates
import LedrappierYoung.Relative

/-!
# Mixed words given the whole factor itinerary

The fast label reveals the full past and the entire future of one factor.
This lowers the information cost of every intermediate word containing
the full factor prefix by exactly the entropy rate of that factor.
-/

open MeasureTheory SmoothDynamics.GrowthTransport SmoothDynamics.TwoSpeed
open SmoothDynamics.Subordinate SmoothDynamics.ConditionalPlaques SmoothDynamicsErgodic
open InvariantGraphs.PartitionBridge

namespace LedrappierYoung

variable {X I J : Type} [MeasurableSpace X] [MeasurableSpace I] [Fintype I]
    [StandardBorelSpace I] [MeasurableSpace J] [Fintype J] [StandardBorelSpace J]
    {T : X ≃ X} {p : X → I} {b : I → J}
    [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Given the fast label, the missing information in a full word is its
relative entropy. The future of the factor is already known at time zero. -/
theorem full_word_rate (ht : Ergodic T μ) (hi : Measurable T.symm)
    (hp : Measurable p) (hb : Measurable b) :
    ∀ᵐ x ∂μ, HasRate (fun n => (word ht.measurable hp n).mass (fast T p b) μ x)
      (-pastEntropy μ ht.measurable hp - -pastEntropy μ ht.measurable (hb.comp hp)) := by
  have hf := measurable_fast ht.measurable hi hp hb
  have h := rate_of_symbol ht hf (hp.comp ht.measurable) (fast_step T p b hb)
  have he : pastEntropy μ ht.measurable hp = pastEntropy μ ht.measurable (hb.comp hp) +
      cost μ (fastAlg T p b) (hp.comp ht.measurable) :=
    InvariantGraphs.FactorSplit.past_eq_add ht.toMeasurePreserving hi hp hb
  rw [he, neg_add, add_sub_cancel_left]
  filter_upwards [h, ae_same_label (μ := μ) hf] with x hx heq
  have hm (n : ℕ) : (word ht.measurable hp n).mass (fast T p b) μ x =
      SmoothDynamics.ConditionalCylinder.mass μ T (fast T p b) x n := by
    unfold Block.mass SmoothDynamics.ConditionalCylinder.mass
    apply measureReal_congr
    filter_upwards [heq] with y hy
    have h₁ : past T p y = past T p x := congrArg Prod.fst hy
    have h₂ : (fun j : ℕ => b (p (T^[j] y))) = (fun j : ℕ => b (p (T^[j] x))) :=
      congrArg Prod.snd hy
    rw [← shifted_past_iff ht.measurable hp n h₁]
    refine ⟨fun e => Prod.ext e ?_, fun e => congrArg Prod.fst e⟩
    funext j
    simpa only [fast, ← Function.iterate_add_apply] using congrFun h₂ (j + n)
  simp_rw [hm]
  exact hx

/-- The entropy deduction is unchanged for any observation between the
factor prefix and the full word, including a mixed word with many horizons. -/
theorem conditional_word_rate (ht : Ergodic T μ) (hi : Measurable T.symm)
    (hp : Measurable p) (hb : Measurable b) {D : ℕ → Block X} {d : ℝ}
    (hsd : ∀ n, (word ht.measurable (hb.comp hp) n).Coarser (D n))
    (hdp : ∀ n, (D n).Coarser (word ht.measurable hp n))
    (hd : ∀ᵐ x ∂μ, HasRate (fun n => (D n).mass (past T p) μ x) (-d)) :
    ∀ᵐ x ∂μ, HasRate (fun n => (D n).mass (fast T p b) μ x)
      (-(d - pastEntropy μ ht.measurable (hb.comp hp))) := by
  have hsb (n : ℕ) : (word ht.measurable (hb.comp hp) n).info (past T p) ≤ fastAlg T p b := by
    have hf : Measurable[fastAlg T p b] (fast T p b) := measurable_iff_comap_le.mpr le_rfl
    let _ : MeasurableSpace X := fastAlg T p b
    exact (hf.fst.prodMk (measurable_pi_iff.mpr fun j : Fin n =>
      (measurable_pi_apply (j.val+1)).comp hf.snd)).comap_le
  have hfull : ∀ᵐ x ∂μ, HasRate (fun n => (word ht.measurable hp n).mass (past T p) μ x)
      (-pastEntropy μ ht.measurable hp) :=
    factor_rate ht hi hp (measurable_id : Measurable (id : I → I))
  rw [show ∀ u : ℝ, -(d - u) = -d - -u by intro; ring]
  exact Block.relative_rate (measurable_past hi hp) (measurable_fast ht.measurable hi hp hb)
    hsb hsd hdp (factor_rate ht hi hp hb) hd hfull (full_word_rate ht hi hp hb)

end LedrappierYoung
