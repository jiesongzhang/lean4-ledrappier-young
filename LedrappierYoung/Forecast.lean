import LedrappierYoung.Kraft
import LedrappierYoung.TreeWeight
import LedrappierYoung.SymbolWeight
import LedrappierYoung.Slack

/-!
# Pointwise prediction given a transverse code

A decoder knows the code and the already observed prefix. A small correction
at each step suffices to recover an auxiliary finite test. Two tables of
one-step probabilities assign weights to paths. Their total over distinct
words in one fibre is at most one, even if only some paths are decodable.
-/

open MeasureTheory Filter Set InvariantGraphs ErgodicTheory.Entropy
open SmoothDynamics.GrowthTransport SmoothDynamicsErgodic
open InvariantGraphs.RateBridge

namespace LedrappierYoung

variable {X : Type} [MeasurableSpace X] {T : X → X}

/-- The first n values of an observable, starting at time zero. -/
def names (ht : Measurable T) (P : Block X) (n : ℕ) : Block X :=
  ⟨Fin n → P.I, inferInstance, inferInstance, inferInstance, fun x j => P.read (T^[j.val] x),
    measurable_pi_iff.mpr fun j => P.meas.comp (ht.iterate j.val)⟩

/-- Recover the current test from the original label, the code, the observed
prefix and the current correction. Only points of V have to be decoded. -/
def Decodes (T : X → X) (L : Label X) (P R E : Block X) (S : ℕ → Block X)
    (V : Set X) : Prop :=
  ∀ᶠ n in atTop, ∀ j < n, ∀ x ∈ V, ∀ y ∈ V, L.l x = L.l y →
    (S n).read x = (S n).read y →
    (∀ k < j, P.read (T^[k] x) = P.read (T^[k] y)) →
    E.read (T^[j] x) = E.read (T^[j] y) → R.read (T^[j] x) = R.read (T^[j] y)

variable [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {L : Label X} {P R E : Block X} {S : ℕ → Block X} {V : Set X}

/-- The correction cost and the prediction cost are evaluated by Birkhoff
along the original trajectory. Independence of the symbols is unnecessary. -/
theorem Decodes.forecast (h : Decodes T L P R E S V) (ht : Ergodic T μ)
    (hm : MeasurableSet V) :
    ∀ᵐ x ∂μ, x ∈ V → ∃ u : ℕ → ℝ,
      HasRate u (-condEntropy μ (generatedSigmaAlgebra μ (symbolPartition μ R.meas))
        (symbolPartition μ P.meas).cells + -entropy μ (symbolPartition μ E.meas).cells) ∧
      ∀ᶠ n in atTop, (S n).mass L.l μ x * u n ≤ ((n:ℝ)+1)^2 *
        (names ht.measurable P n).mass L.l μ x := by
  classical
  obtain ⟨w, hw, hsw, hw'⟩ := symbol_weight ht R P
  obtain ⟨v, hv, hsv, hv'⟩ := symbol_weight_free ht E
  obtain ⟨N, hN⟩ := h.exists_forall_of_atTop
  let p (j : ℕ) (x : X) := P.read (T^[j] x)
  let r (j : ℕ) (x : X) := R.read (T^[j] x)
  let e (j : ℕ) (x : X) := E.read (T^[j] x)
  let W (n : ℕ) (x : X) := (∏ j ∈ Finset.range n, w (r j x) (p j x)) *
    ∏ j ∈ Finset.range n, v (e j x)
  let W' (n : ℕ) := if N ≤ n then V.indicator (W n) else fun _ => (0 : ℝ)
  let A (n : ℕ) : Label X :=
    ⟨L.Y × (S n).I, inferInstance, inferInstance, (S n).together L.l,
      (S n).together_meas L.l L.meas⟩
  let D := names ht.measurable P
  have hm' (n : ℕ) : Measurable (W' n) := by
    unfold W'
    split
    · apply Measurable.indicator _ hm
      apply Measurable.mul
      · exact Finset.measurable_prod (Finset.range n) fun j _ =>
          (measurable_of_finite (Function.uncurry w)).comp
            ((R.meas.prodMk P.meas).comp (ht.measurable.iterate j))
      · exact Finset.measurable_prod (Finset.range n) fun j _ =>
          (measurable_of_finite v).comp (E.meas.comp (ht.measurable.iterate j))
    · exact measurable_const
  have hc (n : ℕ) (t : Finset X) (he : ∀ x ∈ t, ∀ y ∈ t, (A n).l x = (A n).l y)
      (hi : InjOn (D n).read (t : Set X)) : ∑ x ∈ t, W' n x ≤ 1 := by
    by_cases hn : N ≤ n
    · simp only [W', ite_eq_left hn, indicator, ← Finset.sum_filter]
      apply tree_weight (n := n) _ p e r w v hw hsw hv hsv
      · intro j hj x hx y hy hp hh
        obtain ⟨hxt, hxV⟩ := Finset.mem_filter.mp hx
        obtain ⟨hyt, hyV⟩ := Finset.mem_filter.mp hy
        obtain ⟨hl, hs⟩ := Prod.mk.inj (he x hxt y hyt)
        exact hN n hn j hj x hxV y hyV hl hs hp hh
      · intro x hx y hy hp
        apply hi (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1
        exact funext fun j => hp j.val j.isLt
    · simp [W', hn]
  filter_upwards [hw', hv', ae_kraft (μ := μ) A D W' hm' hc,
    ae_all_iff.mpr fun n => Block.chain (μ := μ) L.meas (S n) (D n)]
    with x hx hy hk hchain hxV
  refine ⟨fun n => W n x, hx.mul hy, ?_⟩
  filter_upwards [hk, eventually_ge_atTop N] with n hn hn'
  simp only [W', ite_eq_left hn', indicator_of_mem hxV] at hn
  have hle : ((S n).pair (D n)).mass L.l μ x ≤ (D n).mass L.l μ x := by
    unfold Block.mass
    rw [Block.pair_cell]
    exact measureReal_mono inter_subset_right
  refine (mul_le_mul_of_nonneg_left hn (Block.mass_nonneg _ _ _)).trans ?_
  rw [mul_left_comm, ← show ((S n).pair (D n)).mass L.l μ x =
    (S n).mass L.l μ x * (D n).mass (A n).l μ x from hchain n]
  exact mul_le_mul_of_nonneg_left hle (by positivity)

/-- An accurate decoder forces the transverse atom to have small mass.
The left factor is the actual word probability under the fine label. -/
theorem Decodes.transverse_cost (h : Decodes T L P R E S V) (ht : Ergodic T μ)
    (hm : MeasurableSet V) {F : Label X} {ε : ℝ}
    (herr : condEntropy μ (generatedSigmaAlgebra μ (symbolPartition μ R.meas))
      (symbolPartition μ P.meas).cells + entropy μ (symbolPartition μ E.meas).cells <
      condEntropy μ F.alg (symbolPartition μ P.meas).cells + ε)
    (hf : ∀ᵐ x ∂μ, HasRate (fun n => (names ht.measurable P n).mass F.l μ x)
      (-condEntropy μ F.alg (symbolPartition μ P.meas).cells)) :
    ∀ᵐ x ∂μ, x ∈ V → ∀ᶠ n in atTop,
      (S n).mass L.l μ x * (names ht.measurable P n).mass F.l μ x ≤
        scale ε n * (names ht.measurable P n).mass L.l μ x := by
  filter_upwards [h.forecast ht hm, hf] with x hx hfx hxV
  obtain ⟨u, hu, hpred⟩ := hx hxV
  have hlim := rate_le_scale (rate_div (polynomial_loss_rate.mul hfx) hu)
    (show _ < ε by linarith only [herr])
  filter_upwards [hlim, hpred, hu.1] with n hn hn' hpos
  let D := names ht.measurable P n
  apply le_of_mul_le_mul_right _ hpos
  calc
    _ = (S n).mass L.l μ x * u n * D.mass F.l μ x := by ring
    _ ≤ ((n:ℝ)+1)^2 * D.mass L.l μ x * D.mass F.l μ x :=
      mul_le_mul_of_nonneg_right hn' (Block.mass_nonneg _ _ _)
    _ = (((n:ℝ)+1)^2 * D.mass F.l μ x) * D.mass L.l μ x := by ring
    _ ≤ scale ε n * u n * D.mass L.l μ x :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hpos).mp hn) (Block.mass_nonneg _ _ _)
    _ = _ := by ring

end LedrappierYoung
