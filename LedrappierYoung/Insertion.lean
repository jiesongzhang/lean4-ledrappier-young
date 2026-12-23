import LedrappierYoung.Words
import LedrappierYoung.Sandwich

/-!
# Inserting a faster coordinate into a mixed observation

Suppose D records at least the first k letters of a slow process, and is
itself determined by the first n slow letters. Add the first k letters of
an intermediate process. The entropy cost is k times the difference of
the two entropy rates, up to a sublinear error. The process defining D
may change arbitrarily with n, subject to these two constraints.
-/

open MeasureTheory Filter
open SmoothDynamics.Subordinate SmoothDynamics.GrowthTransport
open InvariantGraphs.PartitionBridge
open scoped Topology

namespace LedrappierYoung
namespace Block

variable {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace Y] [StandardBorelSpace Y] {μ : Measure X} [IsProbabilityMeasure μ]
  {a : X → Y}

omit [StandardBorelSpace Y] in
theorem mass_of_coarser {U V : Block X} (h : U.Coarser V) (x : X) :
    (U.pair V).mass a μ x = V.mass a μ x := by
  unfold mass
  rw [h.left]

omit [StandardBorelSpace Y] in
theorem mass_pair_cancel {E P : Block X} (h : E.Coarser P) (D : Block X) (x : X) :
    ((D.pair E).pair P).mass a μ x = (D.pair P).mass a μ x := by
  unfold mass
  rw [pair_cell, pair_cell, pair_cell, Set.inter_assoc, ← pair_cell, h.left]

/-- All rates are logarithms of masses per unit time. The first two
refinements S ≤ E ≤ P concern short words. The remaining two S ≤ D ≤ L
describe the information retained from the longer word. -/
theorem insert_rate {P E S L D : ℕ → Block X} {p e s l d : ℝ}
    (ha : Measurable a)
    (hse : ∀ n, (S n).Coarser (E n)) (hep : ∀ n, (E n).Coarser (P n))
    (hsd : ∀ n, (S n).Coarser (D n)) (hdl : ∀ n, (D n).Coarser (L n))
    (hp : ∀ᵐ x ∂μ, HasRate (fun n => (P n).mass a μ x) p)
    (he : ∀ᵐ x ∂μ, HasRate (fun n => (E n).mass a μ x) e)
    (hs : ∀ᵐ x ∂μ, HasRate (fun n => (S n).mass a μ x) s)
    (hl : ∀ᵐ x ∂μ, HasRate (fun n => (L n).mass a μ x) l)
    (hd : ∀ᵐ x ∂μ, HasRate (fun n => (D n).mass a μ x) d)
    (hw : ∀ᵐ x ∂μ, HasRate (fun n => ((L n).pair (P n)).mass a μ x) (p - s + l)) :
    ∀ᵐ x ∂μ, HasRate (fun n => ((D n).pair (E n)).mass a μ x) (e - s + d) := by
  have hmid (n : ℕ) : (E n).Coarser ((D n).pair (E n)) :=
    fun _ _ heq => congrArg Prod.snd heq
  filter_upwards [hp, he, hs, hl, hd, hw, compare (μ := μ) ha hsd E,
    compare (μ := μ) ha (U := E) (V := fun n => (D n).pair (E n)) hmid P,
    compare (μ := μ) ha hdl P] with x hp' he' hs' hl' hd' hw' h₁ h₂ h₃
  refine rate_sandwich hp' he' hs' hl' hd' hw' ?_ ?_ h₃
  · filter_upwards [h₁] with n hn
    rwa [mass_of_coarser (hse n)] at hn
  · filter_upwards [h₂] with n hn
    rwa [mass_of_coarser (hep n), mass_pair_cancel (hep n)] at hn

end Block

variable {X I J K : Type} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace I] [Fintype I] [StandardBorelSpace I]
    [MeasurableSpace J] [Fintype J] [StandardBorelSpace J]
    [MeasurableSpace K] [Fintype K] [StandardBorelSpace K]
    {T : X ≃ X} {μ : Measure X} [IsProbabilityMeasure μ] {p : X → I}
    {b : I → J} {c : I → K} {k : ℕ → ℕ} {θ d : ℝ} {D : ℕ → Block X}

/-- Revealing an intermediate prefix adds precisely its relative entropy
rate times the asymptotic time fraction. No mixing assumption is used. -/
theorem insert_word (ht : Ergodic T μ) (hi : Measurable T.symm)
    (hp : Measurable p) (hb : Measurable b) (hc : Measurable c)
    (hbc : Function.FactorsThrough b c)
    (hk : ∀ n, k n ≤ n) (htop : Tendsto k atTop atTop)
    (hθ : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 θ))
    (hsd : ∀ n, (word ht.measurable (hb.comp hp) (k n)).Coarser (D n))
    (hdl : ∀ n, (D n).Coarser (word ht.measurable (hb.comp hp) n))
    (hd : ∀ᵐ x ∂μ, HasRate (fun n => (D n).mass (past T p) μ x) (-d)) :
    ∀ᵐ x ∂μ, HasRate (fun n =>
      ((D n).pair (word ht.measurable (hc.comp hp) (k n))).mass (past T p) μ x)
      (-(d + θ * (pastEntropy μ ht.measurable (hc.comp hp) -
        pastEntropy μ ht.measurable (hb.comp hp)))) := by
  have hse (n : ℕ) := word_coarser ht.measurable (hb.comp hp) (hc.comp hp)
    (fun _ _ e => hbc e) (le_refl (k n))
  have hep (n : ℕ) := word_coarser ht.measurable (hc.comp hp) hp
    (fun _ _ e => congrArg c e) (le_refl (k n))
  have hf : ∀ᵐ x ∂μ, HasRate (fun n => (word ht.measurable hp (k n)).mass (past T p) μ x)
      (-θ * pastEntropy μ ht.measurable hp) :=
    subword_rate ht hi hp (measurable_id : Measurable (id : I → I)) htop hθ
  have hw := pair_rate ht hi hp hb hk hθ
  rw [show ∀ u v : ℝ, -θ * u - (1 - θ) * v = -θ * u - -θ * v + -v by intros; ring] at hw
  have h := Block.insert_rate (measurable_past hi hp) hse hep hsd hdl hf
    (subword_rate ht hi hp hc htop hθ) (subword_rate ht hi hp hb htop hθ)
    (factor_rate ht hi hp hb) hd hw
  rwa [show ∀ u v : ℝ, -(d + θ * (u - v)) = -θ * u - -θ * v + -d by intros; ring]

end LedrappierYoung
