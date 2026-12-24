import LedrappierYoung.RecurrentTower
import LedrappierYoung.TerminalBlock
import LedrappierYoung.LeafCoordinates
import LedrappierYoung.CompleteFlag

/-!
# Entropy and dimension from recurrent backward estimates

The inputs refer to the transformation, the observation, and its fast
relations. The proof constructs the labels, applies the same finite
refinement at every step and derives the relative mass comparisons.
The terminal condition is used only to identify the final entropy.
-/

open MeasureTheory Set Filter InvariantGraphs InvariantGraphs.LedrappierYoung
open SmoothDynamics.Subordinate SmoothDynamics.FastLeaves ErgodicTheory.Entropy

namespace LedrappierYoung.Recurrent

variable {X I : Type} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ X} {a : X → I} {q : ℕ} {τ χ : ℕ → ℝ} {U E : Set X} {L : ℕ → Label X}
    {rank : ℕ → ℕ}

/-- The geometric classes before constructing a measurable label. -/
def relation (T : X ≃ X) (a : X → I) (τ : ℕ → ℝ) (i : ℕ) : X → X → Prop :=
  if i = 0 then Eq else fun x y => past T a x = past T a y ∧ y ∈ leaf T (τ i) x

/-- One system of transverse coordinates per successive pair. -/
def Coordinates (μ : Measure X) (T : X ≃ X) (a : X → I) (U : Set X) (q : ℕ)
    (τ χ : ℕ → ℝ) (rank : ℕ → ℕ) : Prop :=
  ∀ i, i < q → LeafCoordinates μ T U (relation T a τ (i+1)) (relation T a τ i)
    (rank (i+1)) (χ (i+1))

variable [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure μ]
    [MeasurableSpace I] [StandardBorelSpace I]

namespace Tower

variable (H : Tower μ T a U q τ χ E L)
include H

omit [MeasurableSpace I] [StandardBorelSpace I] [IsProbabilityMeasure μ] in
theorem on_core (i : ℕ) (hi : i ≤ q) (x : X) (hx : x ∈ E) (y : X) (hy : y ∈ E) :
    (L i).l x = (L i).l y ↔ relation T a τ i x y := by
  cases i with
  | zero => rw [H.zero]; rfl
  | succ i => exact (H.codes _ (Nat.succ_pos i) hi).on_core _ hx _ hy

omit [MeasurableSpace I] [StandardBorelSpace I] [IsProbabilityMeasure μ] in
theorem holder (h : Coordinates μ T a U q τ χ rank) (i : ℕ) (hi : i < q) :
    HolderBound μ T (L (i+1)) (L i) (rank (i+1)) (χ (i+1)) := by
  apply (h i hi).holder H.measurable H.full H.subset H.invariant
    (H.on_core _ hi) (H.on_core _ hi.le)
  intro x y he
  cases i with
  | zero => rw [H.zero] at he; exact Or.inl he
  | succ i =>
    exact (((H.codes _ (Nat.succ_pos i) hi.le) _ _).mp he).imp_right fun h' => ⟨h'.1, h'.2.1⟩

/-- A countable observation with uniformly bounded successor lists suffices
for all partial dimensions. No terminal hypothesis is needed. -/
theorem partial_formula [Countable I] (ht : Ergodic T μ) (ha : Measurable a)
    (hbr : BoundedBranches T a) (hmesh : HasMesh X)
    (hg : Coordinates μ T a U q τ χ rank) :
    let h := flagEntropy μ T L
    let γ := fun i => (h (i+1) - h i) / χ (i+1)
    (∀ i, i < q → 0 ≤ γ i ∧ γ i ≤ (rank (i+1) : ℝ)) ∧
    h q = ∑ i ∈ Finset.range q, χ (i+1) * γ i ∧
    ∀ᵐ x ∂μ, ∀ i, i ≤ q → Exact ((L i).law μ x) (∑ j ∈ Finset.range i, γ j) := by
  obtain ⟨P, hp⟩ := H.common ht.measurable ha hbr
  have he : (fun i => PartialEntropy.value (L i).alg μ T) = flagEntropy μ T L := by
    funext i
    cases i with
    | zero =>
      rw [(hp 0 (Nat.zero_le _)).entropy ht.measurable, H.zero, Fast.points_alg,
        condEntropy_full_eq_zero]
      rfl
    | succ i => rfl
  have h := partial_flag (q := q) L χ rank ht hmesh (d := 0)
    (by rw [H.zero]; exact points_dimension) H.nested
    (fun i hi => ⟨P, hp i hi.le, hp _ hi⟩) (fun _ hi => H.positive _ (Nat.succ_pos _) hi)
    (fun _ hi => (H.shrinks ht _ (Nat.succ_pos _) hi).onPieces) (H.holder hg)
  rw [he] at h
  exact ⟨h.1, by simpa only [show flagEntropy μ T L 0 = 0 from rfl, sub_zero] using h.2.1,
    by simpa only [zero_add] using h.2.2⟩

/-- Recover the terminal entropy and the entire flag. The countable
past is recovered by a finite observation marking returns to a single symbol. -/
theorem formula [Countable I] (ht : Ergodic T μ) (ha : Measurable a)
    (hbr : BoundedBranches T a) (hq : 1 ≤ q) (htm : TerminalBlock μ T a U (τ q))
    (hmesh : HasMesh X) (hg : Coordinates μ T a U q τ χ rank) :
    ∃ δ, FlagFormula μ T L q χ δ ∧
      ∀ i, i < q → δ (i+1) - δ i ≤ (rank (i+1) : ℝ) := by
  let f : X ≃ᵐ X := ⟨T, ht.measurable, GeometricBound.inverse_measurable ht.measurable⟩
  have hi : Ergodic T.symm μ := Ergodic.symm (e := f) ht
  obtain ⟨P, hp⟩ := H.common ht.measurable ha hbr
  have hend := (H.codes q hq le_rfl).endpoint ht hi ha hbr H.measurable H.full H.subset
    H.invariant htm (H.shrinks ht q hq le_rfl) (H.positive q hq le_rfl)
  exact complete_flag ht hq H.zero hend (H.generates ht) H.nested hp
    (fun _ hi => H.positive _ (Nat.succ_pos _) hi)
    (fun _ hi => (H.shrinks ht _ (Nat.succ_pos _) hi).onPieces) (H.holder hg) hmesh

end Tower

/-- Construct the partition and prove the formula directly from regular
blocks and transverse coordinates. No measurable flag is supplied. -/
theorem Data.formula [Countable I] (D : Data μ T a U q τ χ) (ht : Ergodic T μ)
    (hi : Continuous T.symm) (ha : Measurable a) (hbr : BoundedBranches T a) (hq : 1 ≤ q)
    (htm : TerminalBlock μ T a U (τ q)) (hmesh : HasMesh X)
    (hg : Coordinates μ T a U q τ χ rank) :
    ∃ E L, Tower μ T a U q τ χ E L ∧ ∃ δ, FlagFormula μ T L q χ δ ∧
      ∀ i, i < q → δ (i+1) - δ i ≤ (rank (i+1) : ℝ) := by
  obtain ⟨E, L, H⟩ := D.exists_tower ht hi ha
  exact ⟨E, L, H, H.formula ht ha hbr hq htm hmesh hg⟩

end LedrappierYoung.Recurrent
