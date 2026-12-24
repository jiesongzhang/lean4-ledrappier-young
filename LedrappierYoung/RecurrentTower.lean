import LedrappierYoung.RecurrentPlaques
import LedrappierYoung.LeafClearance
import LedrappierYoung.PartialFlag

/-!
# Nested measurable partitions on recurrent blocks

All levels use a single observed past and a common invariant conull set.
Their atoms inside this set are the intersections of past fibres with
fast leaves. Outside it the labels distinguish every point. The data
used for the construction involve only pairs of points and the dynamics.
-/

open MeasureTheory Filter Set InvariantGraphs SmoothDynamics.Subordinate
open SmoothDynamics.FastLeaves

namespace LedrappierYoung.Recurrent

variable {X I : Type} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ X} {a : X → I} {q : ℕ} {τ χ : ℕ → ℝ} {U E : Set X} {L : ℕ → Label X}

/-- Geometric input, with decreasing cutoffs from fast to slow. -/
structure Data (μ : Measure X) (T : X ≃ X) (a : X → I) (U : Set X)
    (q : ℕ) (τ χ : ℕ → ℝ) : Prop where
  measurable : MeasurableSet U
  full : ∀ᵐ x ∂μ, x ∈ U
  invariant : ∀ x, T x ∈ U ↔ x ∈ U
  gap : ∀ i, 1 ≤ i → i ≤ q → max 0 (τ i) < χ i
  order : ∀ i, 1 ≤ i → i < q → τ (i+1) ≤ τ i
  blocks : ∀ i, 1 ≤ i → i ≤ q → Blocks μ T a U (τ i) (χ i)

variable [StandardBorelSpace X]

/-- The common invariant set is retained so that geometric and
measure-theoretic statements can use the same exceptional set. -/

structure Tower (μ : Measure X) (T : X ≃ X) (a : X → I) (U : Set X)
    (q : ℕ) (τ χ : ℕ → ℝ) (E : Set X) (L : ℕ → Label X) : Prop where
  data : Data μ T a U q τ χ
  measurable : MeasurableSet E
  full : ∀ᵐ x ∂μ, x ∈ E
  subset : E ⊆ U
  invariant : ∀ x, T x ∈ E ↔ x ∈ E
  zero : L 0 = Fast.points X
  codes : ∀ i, 1 ≤ i → i ≤ q → Codes T a (τ i) E (L i)

variable [IsProbabilityMeasure μ]

section Build

variable [CompactSpace X] [BorelSpace X] [MeasurableSpace I] [StandardBorelSpace I]

/-- No lower bound on the measure of a block is needed beyond positivity.
The blocks used at different levels need not intersect. -/
theorem Data.exists_tower (D : Data μ T a U q τ χ) (ht : Ergodic T μ)
    (hi : Continuous T.symm) (ha : Measurable a) :
    ∃ E L, Tower μ T a U q τ χ E L := by
  classical
  have : Nonempty X := ⟨D.full.exists.choose⟩
  let f : X ≃ᵐ X := ⟨T, ht.measurable, hi.measurable⟩
  have hi' : Ergodic T.symm μ := Ergodic.symm (e := f) ht
  have raw (i : ℕ) : ∃ c : X → ℕ → ℕ → Bool, Measurable c ∧
      ∃ V : Set X, MeasurableSet V ∧ (∀ᵐ x ∂μ, x ∈ V) ∧
      (1 ≤ i → i ≤ q → ∀ x ∈ V, ∀ y ∈ V,
        c x = c y ↔ past T a x = past T a y ∧ y ∈ leaf T (τ i) x) := by
    by_cases h : 1 ≤ i ∧ i ≤ q
    · obtain ⟨c, hc, V, hV, hv, hcode⟩ := (D.blocks i h.1 h.2).code (D.gap i h.1 h.2)
        hi hi' ha D.measurable D.full D.invariant
      exact ⟨c, hc, V, hV, hv, fun _ _ => hcode⟩
    · exact ⟨fun _ _ _ => false, measurable_const, univ, MeasurableSet.univ,
        ae_of_all _ fun _ => mem_univ _, fun h₁ h₂ => (h ⟨h₁, h₂⟩).elim⟩
  choose c hc V hV hv hcode using raw
  have hu : ∀ᵐ x ∂μ, x ∈ U ∩ ⋂ i, V i := by
    filter_upwards [D.full, ae_all_iff.mpr hv] with x hx hx' using ⟨hx, mem_iInter.mpr hx'⟩
  obtain ⟨E, he, he', hs, hinv⟩ := invariant_core ht.toMeasurePreserving
    hi'.toMeasurePreserving (D.measurable.inter (.iInter hV)) hu
  have hV' (i : ℕ) : E ⊆ V i := fun _ hx => mem_iInter.mp (hs hx).2 i
  have labels (i : ℕ) : ∃ A : Label X, 1 ≤ i → i ≤ q → Codes T a (τ i) E A := by
    by_cases h : 1 ≤ i ∧ i ≤ q
    · obtain ⟨A, hA⟩ := restrict_code (hc i) he (fun x hx y hy =>
        hcode i h.1 h.2 x (hV' i hx) y (hV' i hy))
      exact ⟨A, fun _ _ => hA⟩
    · exact ⟨Fast.points X, fun h₁ h₂ => (h ⟨h₁, h₂⟩).elim⟩
  choose A hA using labels
  refine ⟨E, fun i => if i = 0 then Fast.points X else A i, D, he, he',
    fun _ hx => (hs hx).1, hinv, rfl, ?_⟩
  intro i hi hiq
  rw [ite_eq_right (Nat.ne_of_gt hi)]
  exact hA i hi hiq

end Build

namespace Tower

variable (H : Tower μ T a U q τ χ E L)
include H

omit [IsProbabilityMeasure μ] in
theorem positive (i : ℕ) (hi : 1 ≤ i) (hiq : i ≤ q) : 0 < χ i :=
  (max_lt_iff.mp (H.data.gap i hi hiq)).1

theorem shrinks (ht : Ergodic T μ) (i : ℕ) (hi : 1 ≤ i) (hiq : i ≤ q) :
    Shrinks μ T (L i) (χ i) :=
  (H.codes i hi hiq).shrinks ht H.invariant H.subset (H.data.blocks i hi hiq)
    (H.data.gap i hi hiq)

theorem generates (ht : Ergodic T μ) (i : ℕ) (hi : 1 ≤ i) (hiq : i ≤ q) :
    ∃ V : Set X, MeasurableSet V ∧ (∀ᵐ x ∂μ, x ∈ V) ∧
      Set.InjOn (fun x (n : ℕ) => (L i).l (T^[n] x)) V :=
  separates_of_shrinks (H.shrinks ht i hi hiq) (H.positive i hi hiq)

omit [IsProbabilityMeasure μ] in
theorem nested (i : ℕ) (hi : i < q) : (L (i+1)).alg ≤ (L i).alg := by
  cases i with
  | zero =>
    rw [H.zero, Fast.points_alg]
    exact (L 1).le
  | succ i =>
    exact (H.codes _ (Nat.succ_pos i) hi.le).nested (H.codes _ (Nat.succ_pos _) hi)
      (H.data.order _ (Nat.succ_pos i) hi)

omit [IsProbabilityMeasure μ] in
theorem common [MeasurableSpace I] [StandardBorelSpace I] [Countable I]
    (ht : Measurable T) (ha : Measurable a) (hbr : BoundedBranches T a) :
    ∃ P : Block X, ∀ i, i ≤ q → RefinesBy T (L i) P := by
  obtain ⟨P, hp⟩ := hbr.code ht ha
  refine ⟨P, fun i hi => ?_⟩
  cases i with
  | zero => rw [H.zero]; exact points_refines T P
  | succ i => exact (H.codes _ (Nat.succ_pos _) hi).refines H.invariant hp

/-- Relative to E, each atom contains a neighbourhood in the weighted
backward metric on the fast set. The cutoff defining this neighbourhood
can be strictly larger than the cutoff used to construct the atom. -/
theorem subordinate [CompactSpace X] [BorelSpace X] (hi : Ergodic T.symm μ)
    (i : ℕ) (hi₁ : 1 ≤ i) (hiq : i ≤ q) {s : ℝ} (hs : τ i ≤ s) (hs' : s < χ i)
    (hclear : ClearPast μ T a U s) :
    ∀ᵐ x ∂μ, ∃ δ : ℝ, 0 < δ ∧
      (∀ y ∈ E, y ∈ leaf T s x → (∀ n : ℕ,
        dist (T.symm^[n] x) (T.symm^[n] y) ≤ δ * scale (-s) n) → (L i).l x = (L i).l y) ∧
      (∀ y, (L i).l x = (L i).l y → y ∈ leaf T s x) := by
  have hc := H.codes i hi₁ hiq
  filter_upwards [H.full, hclear, hc.fast hi H.invariant H.subset
    (H.data.blocks i hi₁ hiq) (H.data.gap i hi₁ hiq) hs'] with x hx hcl hout
  obtain ⟨δ, hd, h⟩ := hcl
  exact ⟨δ, hd, fun y hy hy' hclose => (hc.on_core x hx y hy).mpr
    ⟨h y (H.subset hy) hy' hclose, leaf_antitone hs hy'⟩, hout⟩

end Tower
end LedrappierYoung.Recurrent
