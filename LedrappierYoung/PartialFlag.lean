import LedrappierYoung.LabelStep
import LedrappierYoung.ChartFlag

/-!
# Partial entropy and dimension along a segment of a measurable flag

The starting label can be an arbitrary plaque with known local dimension.
Each pair of adjacent levels has a common finite refinement symbol. No
generating property, equality with KS entropy, or tube construction is used.
-/

open MeasureTheory Metric Set Filter InvariantGraphs ErgodicTheory.Entropy
open SmoothDynamics.ConditionalPlaques SmoothDynamics.LocalDimension
open InvariantGraphs.LedrappierYoung InvariantGraphs.PartitionBridge
open SmoothDynamicsErgodic
open scoped Topology

namespace LedrappierYoung

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ X}
    {L F : Label X} {P : Block X} {m : ℕ} {χ d : ℝ}

/-- One step at a positive rate. All entropies here are suprema over
finite observations, even when neither partition is generating. -/
theorem WindowBound.increment (H : WindowBound μ T L F m χ)
    (ht : Ergodic T μ) (hχ : 0 < χ) (hmesh : HasMesh X)
    (hsh : ShrinksOnPieces μ T L χ) (hlf : L.alg ≤ F.alg)
    (hl : RefinesBy T L P) (hf : RefinesBy T F P)
    (hd : ∀ᵐ x ∂μ, HasLocalDimension (F.law μ x) x d) :
    let γ := (PartialEntropy.value L.alg μ T - PartialEntropy.value F.alg μ T) / χ
    (0 ≤ γ ∧ γ ≤ (m : ℝ)) ∧ ∀ᵐ x ∂μ, HasLocalDimension (L.law μ x) x (d + γ) := by
  rw [hl.entropy ht.measurable, hf.entropy ht.measurable]
  constructor
  · refine ⟨div_nonneg (sub_nonneg.mpr (condEntropy_mono_of_le hlf F.le _)) hχ.le, ?_⟩
    apply (div_le_iff₀' hχ).mpr
    apply H.entropy_gap ht (symbol μ P.meas)
    rw [symbol_alg, sup_comm, hl.refinement ht.measurable]
  · have hf' := hf.word_rate ht
    have hr := H.relative ht hmesh hsh hlf P hl hf'
    filter_upwards [hd, hr, hf', hl.word_rate ht] with x hx h ha hb
    have hv : Monotone (fun r => (law μ L.l x).real (ball x r)) :=
      fun _ _ he => measureReal_mono (ball_subset_ball he)
    exact h.next hχ hx hv ha hb

/-- Apply the finite-window argument to a one-step chart. -/
theorem HolderBound.increment (H : HolderBound μ T L F m χ)
    (ht : Ergodic T μ) (hχ : 0 < χ) (hmesh : HasMesh X)
    (hsh : ShrinksOnPieces μ T L χ) (hlf : L.alg ≤ F.alg)
    (hl : RefinesBy T L P) (hf : RefinesBy T F P)
    (hd : ∀ᵐ x ∂μ, HasLocalDimension (F.law μ x) x d) :
    let γ := (PartialEntropy.value L.alg μ T - PartialEntropy.value F.alg μ T) / χ
    (0 ≤ γ ∧ γ ≤ (m : ℝ)) ∧ ∀ᵐ x ∂μ, HasLocalDimension (L.law μ x) x (d + γ) := by
  exact (H.windows ht (fun x y h => ((hl x y).mp h).2) hχ).increment ht hχ hmesh hsh hlf hl hf hd

omit [MetricSpace X] in
/-- For an invertible system any symbol is compatible with point atoms. -/
theorem points_refines (T : X ≃ X) (P : Block X) : RefinesBy T (Fast.points X) P := by
  intro x y
  change T x = T y ↔ P.read x = P.read y ∧ x = y
  rw [T.injective.eq_iff]
  exact ⟨fun h => ⟨congrArg _ h, h⟩, And.right⟩

/-- Point atoms supply the base dimension without any chart. -/
theorem points_dimension :
    ∀ᵐ x ∂μ, HasLocalDimension ((Fast.points X).law μ x) x 0 := by
  filter_upwards [Fast.points_mass (μ := μ)] with x hx
  have he : ∀ᶠ r in 𝓝[>] (0 : ℝ), ((Fast.points X).law μ x).real (ball x r) = 1 := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact hx _ (mem_ball_self hr)
  refine ⟨he.mono fun _ h => zero_lt_one.trans_eq h.symm, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [he] with r hr
  simp [hr]

variable [BorelSpace X] [SecondCountableTopology X]

/-- Start at dimension d and add the normalized partial entropy increments.
The common symbol may vary from step to step. The endpoint is a partial
entropy, so the conclusion also applies to proper subflags. -/
theorem partial_flag_of_windows {q : ℕ} (A : ℕ → Label X) (χ : ℕ → ℝ) (rank : ℕ → ℕ)
    (ht : Ergodic T μ) (hmesh : HasMesh X)
    (hd : ∀ᵐ x ∂μ, HasLocalDimension ((A 0).law μ x) x d)
    (hn : ∀ i, i < q → (A (i+1)).alg ≤ (A i).alg)
    (hp : ∀ i, i < q → ∃ P, RefinesBy T (A i) P ∧ RefinesBy T (A (i+1)) P)
    (hc : ∀ i, i < q → 0 < χ (i+1))
    (hs : ∀ i, i < q → ShrinksOnPieces μ T (A (i+1)) (χ (i+1)))
    (hb : ∀ i, i < q → WindowBound μ T (A (i+1)) (A i) (rank (i+1)) (χ (i+1))) :
    let h := fun i => PartialEntropy.value (A i).alg μ T
    let γ := fun i => (h (i+1) - h i) / χ (i+1)
    (∀ i, i < q → 0 ≤ γ i ∧ γ i ≤ (rank (i+1) : ℝ)) ∧
    h q - h 0 = ∑ i ∈ Finset.range q, χ (i+1) * γ i ∧
    ∀ᵐ x ∂μ, ∀ i, i ≤ q → Exact ((A i).law μ x) (d + ∑ j ∈ Finset.range i, γ j) := by
  intro h γ
  have step (i : ℕ) (hi : i < q) {b : ℝ}
      (hd' : ∀ᵐ x ∂μ, HasLocalDimension ((A i).law μ x) x b) :
      (0 ≤ γ i ∧ γ i ≤ (rank (i+1) : ℝ)) ∧
        ∀ᵐ x ∂μ, HasLocalDimension ((A (i+1)).law μ x) x (b + γ i) := by
    obtain ⟨P, hf, hl⟩ := hp i hi
    exact (hb i hi).increment ht (hc i hi) hmesh (hs i hi) (hn i hi) hl hf hd'
  have dim (i) (hi : i ≤ q) : ∀ᵐ x ∂μ, HasLocalDimension ((A i).law μ x) x
      (d + ∑ j ∈ Finset.range i, γ j) := by
    induction i with
    | zero => simpa using hd
    | succ i ih =>
      rw [Finset.sum_range_succ, ← add_assoc]
      exact (step i hi (ih (Nat.le_of_lt hi))).2
  refine ⟨fun i hi => (step i hi (dim i hi.le)).1, ?_, ?_⟩
  · calc
      _ = ∑ i ∈ Finset.range q, (h (i+1) - h i) := (Finset.sum_range_sub h q).symm
      _ = _ := by
        refine Finset.sum_congr rfl fun i hi => ?_
        exact (mul_div_cancel₀ _ (hc i (Finset.mem_range.mp hi)).ne').symm
  · refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun hi => ?_
    exact exact_on_plaques (A i).meas (dim i hi)

/-- Partial formula under the one-step chart criterion. -/
theorem partial_flag {q : ℕ} (A : ℕ → Label X) (χ : ℕ → ℝ) (rank : ℕ → ℕ)
    (ht : Ergodic T μ) (hmesh : HasMesh X)
    (hd : ∀ᵐ x ∂μ, HasLocalDimension ((A 0).law μ x) x d)
    (hn : ∀ i, i < q → (A (i+1)).alg ≤ (A i).alg)
    (hp : ∀ i, i < q → ∃ P, RefinesBy T (A i) P ∧ RefinesBy T (A (i+1)) P)
    (hc : ∀ i, i < q → 0 < χ (i+1))
    (hs : ∀ i, i < q → ShrinksOnPieces μ T (A (i+1)) (χ (i+1)))
    (hb : ∀ i, i < q → HolderBound μ T (A (i+1)) (A i) (rank (i+1)) (χ (i+1))) :
    let h := fun i => PartialEntropy.value (A i).alg μ T
    let γ := fun i => (h (i+1) - h i) / χ (i+1)
    (∀ i, i < q → 0 ≤ γ i ∧ γ i ≤ (rank (i+1) : ℝ)) ∧
    h q - h 0 = ∑ i ∈ Finset.range q, χ (i+1) * γ i ∧
    ∀ᵐ x ∂μ, ∀ i, i ≤ q → Exact ((A i).law μ x) (d + ∑ j ∈ Finset.range i, γ j) := by
  apply partial_flag_of_windows A χ rank ht hmesh hd hn hp hc hs
  intro i hi
  obtain ⟨_, _, hl⟩ := hp i hi
  exact (hb i hi).windows ht (fun x y h => ((hl x y).mp h).2) (hc i hi)

namespace Fast.Tower

variable {Y I : Type} [MetricSpace Y] [MeasurableSpace Y] [CompactSpace Y] [BorelSpace Y]
    [mI : MeasurableSpace I] [StandardBorelSpace I] [Fintype I] {ν : Measure Y}
    [IsProbabilityMeasure ν] {S : Y ≃ Y} {ε D : ℝ} {ρ : ℕ → ℝ} {q : ℕ}
    {a : Y → I} {A : ℕ → Label Y} (H : Tower ν S ε D ρ q a A)
include H

/-- The flag can terminate at a proper fast plaque. The sum now computes
the partial entropy of that plaque and requires no endpoint hypothesis. -/
theorem partial_formula (ht : Ergodic S ν)
    {χ : ℕ → ℝ} (hc : ∀ i, 1 ≤ i → i ≤ q → 0 < χ i)
    (hmesh : HasMesh Y) {rank : ℕ → ℕ}
    (hsh : ∀ i, 1 ≤ i → i ≤ q → ShrinksOnPieces ν S (A i) (χ i))
    (hb : ∀ i, i < q → HolderBound ν S (A (i+1))
      (if i = 0 then points Y else A i) (rank (i+1)) (χ (i+1))) :
    let h := flagEntropy ν S A
    let γ := fun i => (h (i+1) - h i) / χ (i+1)
    (∀ i, i < q → 0 ≤ γ i ∧ γ i ≤ (rank (i+1) : ℝ)) ∧
    h q = ∑ i ∈ Finset.range q, χ (i+1) * γ i ∧
    ∀ᵐ x ∂ν, ∀ i, 1 ≤ i → i ≤ q → Exact ((A i).law ν x) (∑ j ∈ Finset.range i, γ j) := by
  let B (i : ℕ) := if i = 0 then points Y else A i
  let P : Block Y := ⟨I, inferInstance, mI, inferInstance, a ∘ S, H.measurable.comp ht.measurable⟩
  have hn (i : ℕ) (hi : i < q) : (B (i+1)).alg ≤ (B i).alg := by
    cases i with
    | zero => exact (A 1).le.trans_eq points_alg.symm
    | succ i => exact H.nested _ _ (Nat.succ_pos i) (Nat.le_succ _) hi
  have hr (i) (hi : i ≤ q) : RefinesBy S (B i) P := by
    cases i with
    | zero => exact points_refines S P
    | succ i => exact H.step _ (Nat.succ_pos _) hi
  have he : (fun i => PartialEntropy.value (B i).alg ν S) = flagEntropy ν S A := by
    funext i
    cases i with
    | zero =>
      rw [(hr 0 (Nat.zero_le _)).entropy ht.measurable]
      change condEntropy ν (points Y).alg _ = 0
      rw [points_alg, condEntropy_full_eq_zero]
    | succ i => rfl
  have h := partial_flag (q := q) B χ rank ht hmesh points_dimension hn
    (fun i hi => ⟨P, hr i hi.le, hr (i+1) hi⟩) (fun _ hi => hc _ (Nat.succ_pos _) hi)
    (fun _ hi => hsh _ (Nat.succ_pos _) hi) hb
  rw [he] at h
  refine ⟨h.1, ?_, ?_⟩
  · simpa only [show flagEntropy ν S A 0 = 0 from rfl, sub_zero] using h.2.1
  · filter_upwards [h.2.2] with x hx i hi hiq
    simpa only [B, ite_eq_right (Nat.ne_of_gt hi), zero_add] using hx i hiq

end Fast.Tower
end LedrappierYoung
