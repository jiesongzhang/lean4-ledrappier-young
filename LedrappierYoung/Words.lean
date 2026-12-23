import LedrappierYoung.Blocks
import FactorSplit

/-!
# Finite words measured relative to the full past

For any factor of the alphabet, the cost per future symbol given the full
past equals the entropy rate of the factor itself. We also record the joint
cost of a short full word and a long factor word. These two identities give
the boundary cases for conditioning on a mixture of factor words.
-/

open MeasureTheory Filter
open SmoothDynamics.Subordinate SmoothDynamics.TwoSpeed SmoothDynamics.GrowthTransport
open SmoothDynamics.ConditionalPlaques SmoothDynamicsErgodic
open InvariantGraphs.PartitionBridge InvariantGraphs.ProductGeometry
open scoped Topology

namespace LedrappierYoung

variable {X I J : Type} [MeasurableSpace X] [MeasurableSpace I] [Fintype I]
  [StandardBorelSpace I] [MeasurableSpace J] [Fintype J] [StandardBorelSpace J]
  {T : X ≃ X} {p : X → I} {b : I → J}

/-- Symbols at times 1 through n. The present is already in the past. -/
def word (ht : Measurable T) (hp : Measurable p) (n : ℕ) : Block X :=
  ⟨Fin n → I, inferInstance, inferInstance, inferInstance,
    fun x j => p (T^[j.val+1] x),
    measurable_pi_iff.mpr fun j => hp.comp (ht.iterate (j.val+1))⟩

theorem word_coarser {K : Type} [MeasurableSpace K] [Fintype K] [StandardBorelSpace K]
    (ht : Measurable T) {q : X → K} (hq : Measurable q) (hp : Measurable p)
    (hf : Function.FactorsThrough q p) {k n : ℕ} (hk : k ≤ n) :
    (word ht hq k).Coarser (word ht hp n) := by
  intro x y h
  funext j
  exact hf (congrFun h (Fin.castLE hk j))

theorem shifted_past_iff (ht : Measurable T) (hp : Measurable p) (n : ℕ) {x y : X}
    (h : past T p y = past T p x) :
    past T p (T^[n] y) = past T p (T^[n] x) ↔ y ∈ (word ht hp n).cell x := by
  induction n with
  | zero => exact ⟨fun _ => funext fun j => Fin.elim0 j, fun _ => h⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    constructor
    · intro e
      have h' : past T p (T^[n] y) = past T p (T^[n] x) :=
        funext fun j => by simpa only [past_succ] using congrFun e (j+1)
      funext j
      refine Fin.lastCases ?_ (fun i => congrFun (ih.mp h') i) j
      change p (T^[n+1] y) = p (T^[n+1] x)
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact congrFun e 0
    · intro e
      have h' := ih.mpr (funext fun j => congrFun e j.castSucc)
      funext i
      cases i with
      | zero =>
        simpa only [word, Fin.val_last, Function.iterate_succ_apply', past_zero]
          using congrFun e (Fin.last n)
      | succ i => simpa only [past_succ] using congrFun h' i

variable [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {k : ℕ → ℕ} {θ : ℝ}

/-- Joint mass at two horizons, expressed with finite words instead of infinite names. -/
theorem pair_rate (ht : Ergodic T μ) (hi : Measurable T.symm)
    (hp : Measurable p) (hb : Measurable b) (hk : ∀ n, k n ≤ n)
    (hθ : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 θ)) :
    ∀ᵐ x ∂μ, HasRate (fun n => ((word ht.measurable (hb.comp hp) n).pair
      (word ht.measurable hp (k n))).mass (past T p) μ x)
      (-θ * pastEntropy μ ht.measurable hp -
        (1 - θ) * pastEntropy μ ht.measurable (hb.comp hp)) := by
  let H := pastEntropy μ ht.measurable hp
  let S := pastEntropy μ ht.measurable (hb.comp hp)
  have he : H = S + cost μ (fastAlg T p b) (hp.comp ht.measurable) :=
    InvariantGraphs.FactorSplit.past_eq_add ht.toMeasurePreserving hi hp hb
  have he' : -(cost μ (pastAlg T p) (hp.comp ht.measurable) -
      (1 - θ) * cost μ (fastAlg T p b) (hp.comp ht.measurable)) =
      -θ * H - (1 - θ) * S := by
    change -(H - (1 - θ) * _) = _
    rw [he]
    ring
  have hr := rectangle_rate ht hi hp hb hk hθ
  rw [he'] at hr
  filter_upwards [hr, ae_same_label (μ := μ) (measurable_past hi hp)] with x hx heq
  have hm (n : ℕ) : ((word ht.measurable (hb.comp hp) n).pair
      (word ht.measurable hp (k n))).mass (past T p) μ x = weight T p b μ x (k n) n := by
    unfold Block.mass weight
    rw [Block.pair_cell]
    apply measureReal_congr
    filter_upwards [heq] with y hy
    have hy' : past T (b ∘ p) y = past T (b ∘ p) x :=
      funext fun j => congrArg b (congrFun hy j)
    exact and_comm.trans (and_congr (shifted_past_iff ht.measurable hp (k n) hy).symm
      (shifted_past_iff ht.measurable (hb.comp hp) n hy').symm)
  simp_rw [hm]
  exact hx

theorem factor_rate (ht : Ergodic T μ) (hi : Measurable T.symm)
    (hp : Measurable p) (hb : Measurable b) :
    ∀ᵐ x ∂μ, HasRate (fun n => (word ht.measurable (hb.comp hp) n).mass (past T p) μ x)
      (-pastEntropy μ ht.measurable (hb.comp hp)) := by
  have ht0 : Tendsto (fun n : ℕ => ((0 : ℕ) : ℝ) / n) atTop (𝓝 0) := by simp
  have hr := pair_rate ht hi hp hb (k := fun _ => 0) (fun n => Nat.zero_le n) ht0
  have he (x : X) (n : ℕ) : ((word ht.measurable (hb.comp hp) n).pair
      (word ht.measurable hp 0)).cell x = (word ht.measurable (hb.comp hp) n).cell x := by
    rw [Block.pair_cell]
    exact Set.inter_eq_left.mpr fun _ _ => funext fun i => Fin.elim0 i
  simpa only [Block.mass, he, neg_zero, zero_mul, sub_zero, one_mul, zero_sub] using hr

theorem subword_rate (ht : Ergodic T μ) (hi : Measurable T.symm)
    (hp : Measurable p) (hb : Measurable b) (hk : Tendsto k atTop atTop)
    (hθ : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 θ)) :
    ∀ᵐ x ∂μ, HasRate (fun n => (word ht.measurable (hb.comp hp) (k n)).mass (past T p) μ x)
      (-θ * pastEntropy μ ht.measurable (hb.comp hp)) := by
  filter_upwards [factor_rate ht hi hp hb] with x hx
  simpa only [neg_mul, mul_neg] using rate_subseq hx hk hθ

end LedrappierYoung
