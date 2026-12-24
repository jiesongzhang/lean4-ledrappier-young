import LedrappierYoung.LocalGeometry
import LedrappierYoung.AdaptiveClearance
import LedrappierYoung.LevelCut

/-!
# Constructing the observation as well as the flag

A real log cost controls chart sizes. Bounded changes of the cost and
a leafwise Lipschitz estimate give an integer observation level with
boundary clearance. A shifted grid at this level gives a countable
partition with bounded branching. Geometric estimates are required
only at the prescribed local radii.
-/

open MeasureTheory Set Filter InvariantGraphs InvariantGraphs.LedrappierYoung
open SmoothDynamics.FastLeaves
open scoped NNReal

namespace LedrappierYoung.Recurrent

variable {X I : Type} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ X} {q : ℕ} {τ χ : ℕ → ℝ} {U : Set X} {ρ : X → ℝ}
    {rank : ℕ → ℕ} {s : ℝ}

/-- A neighbourhood in the weighted backward metric, relative to the
common regular set E, and containment in the ambient fast leaf. -/
def SubordinateAt (μ : Measure X) (T : X ≃ X) (E : Set X) (L : Label X) (b : ℝ) : Prop :=
  ∀ᵐ x ∂μ, ∃ δ : ℝ, 0 < δ ∧
    (∀ y ∈ E, y ∈ leaf T b x → (∀ n : ℕ,
      dist (T.symm^[n] x) (T.symm^[n] y) ≤ δ * scale (-b) n) → L.l x = L.l y) ∧
    ∀ y, L.l x = L.l y → y ∈ leaf T b x

variable [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure μ]

/-- All partitions in the conclusion are constructed. The parameter s
specifies a lower limit for the neighbourhood exponents. -/
def Realized (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ X) (a : X → I)
    (U : Set X) (q : ℕ) (τ χ : ℕ → ℝ) (rank : ℕ → ℕ) (s : ℝ) : Prop :=
  ∃ E L, Tower μ T a U q τ χ E L ∧
    (∀ i, 1 ≤ i → i ≤ q → ∀ b, max s (τ i) ≤ b → b < χ i →
      SubordinateAt μ T E (L i) b) ∧
    ∃ δ, FlagFormula μ T L q χ δ ∧
      ∀ i, i < q → δ (i+1) - δ i ≤ (rank (i+1) : ℝ)

/-- Attach the relative neighbourhoods to any complete recurrent formula. -/
theorem Tower.realized {a : X → I} {E : Set X} {L : ℕ → Label X}
    (H : Tower μ T a U q τ χ E L) (ht : Ergodic T μ) (hi : Continuous T.symm)
    (hclear : ClearPast μ T a U s) (hd : ∃ δ, FlagFormula μ T L q χ δ ∧
      ∀ i, i < q → δ (i+1) - δ i ≤ (rank (i+1) : ℝ)) :
    Realized μ T a U q τ χ rank s := by
  let f : X ≃ᵐ X := ⟨T, ht.measurable, hi.measurable⟩
  have hi' : Ergodic T.symm μ := Ergodic.symm (e := f) ht
  exact ⟨E, L, H, fun i hi hiq _ hb hb' => H.subordinate hi' i hi hiq
    (le_max_right _ _ |>.trans hb) hb' (hclear.mono ((le_max_left _ _).trans hb)), hd⟩

omit [CompactSpace X] in
/-- Construct the observation before specifying any transversal. A
transverse coordinate may then depend measurably on the past. -/
theorem adaptive_observation (hinv : ∀ x, T x ∈ U ↔ x ∈ U)
    (ht : Ergodic T μ) (hi : Continuous T.symm)
    {m : ℕ} {π : X → Fin m → ℝ} {K J L : ℝ≥0}
    (hT : LipschitzWith L T) (hπ : LipschitzWith K π) (hj : AntilipschitzWith J π)
    (hs : 0 < s) {c ψ : X → ℝ} (hc : Measurable c) (hn : ∀ x, 0 ≤ c x)
    (hd : ∃ D : ℝ, ∀ x, |c (T x) - c x| ≤ D) (hψ : Integrable ψ μ)
    (hlip : ∀ᵐ x ∂μ, ∀ y ∈ U, y ∈ leaf T s x →
      |c x - c y| ≤ Real.exp (ψ x) * dist x y)
    (hρ : ∀ x, (J:ℝ) / 2 ^ ⌊c x⌋₊ ≤ ρ x) :
    ∃ a : X → ℕ × (Fin m → ℤ), Measurable a ∧ BoundedBranches T a ∧
      (∀ x y, a x = a y → dist x y ≤ ρ x) ∧ ClearPast μ T a U s := by
  let f : X ≃ᵐ X := ⟨T, ht.measurable, hi.measurable⟩
  have hi' : Ergodic T.symm μ := Ergodic.symm (e := f) ht
  obtain ⟨k, d, hk, hkc, hkd, hkl⟩ := clear_levels hi'.toMeasurePreserving
    hinv hs hc hn hd hψ hlip
  obtain ⟨a, ha, hbr, hf, hclear⟩ := exists_adaptive hi' hs hk hkd hkl hT hπ hj
  have hsmall (x y) (h : a x = a y) : dist x y ≤ ρ x := by
    have hle : ⌊c x⌋₊ ≤ k x := Nat.cast_le (α := ℝ) |>.mp
      ((Nat.floor_le (hn x)).trans (hkc x).1)
    exact (hf _ _ h).trans ((div_le_div_of_nonneg_left J.coe_nonneg (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hle)).trans (hρ x))
  exact ⟨a, ha, hbr, hsmall, hclear⟩

namespace Geometry

variable (G : Geometry μ T U ρ q τ χ rank)
include G

theorem realize [MeasurableSpace I] [StandardBorelSpace I] [Countable I] {a : X → I}
    (ht : Ergodic T μ) (hi : Continuous T.symm) (hmesh : HasMesh X)
    (ha : Measurable a) (hbr : BoundedBranches T a)
    (hf : ∀ x y, a x = a y → dist x y ≤ ρ x) (hclear : ClearPast μ T a U s) :
    Realized μ T a U q τ χ rank s := by
  obtain ⟨E, L, H, hd⟩ := (G.data hf).formula ht hi ha hbr G.nonempty (G.terminal_block hf)
    hmesh (G.observed_coordinates hf)
  exact H.realized ht hi hclear hd

/-- The observation can be finite if the local radii are bounded below.
The contraction bounds on the recurrent blocks can still be nonuniform. -/
theorem finite_formula (ht : Ergodic T μ) (hi : Continuous T.symm) (hmesh : HasMesh X)
    (hs : 0 < s) {ε : ℝ} (he : 0 < ε) (hρ : ∀ x, ε ≤ ρ x) :
    ∃ k : ℕ, ∃ a : X → Fin k → Bool, Measurable a ∧
      (∀ x y, a x = a y → dist x y < ε) ∧ Realized μ T a U q τ χ rank s := by
  let f : X ≃ᵐ X := ⟨T, ht.measurable, hi.measurable⟩
  obtain ⟨k, a, ha, hf, hc⟩ := exists_clear he hs ht.toMeasurePreserving
    (MeasurePreserving.symm f ht.toMeasurePreserving) U
  exact ⟨k, a, ha, hf, G.realize ht hi hmesh ha (BoundedBranches.of_finite T a)
    (fun x y h => (hf x y h).le.trans (hρ x)) hc⟩

/-- The real cost may be unbounded and need not be integrable. Only
the logarithm of its leafwise Lipschitz bound is assumed integrable.
The ambient chart π is separate from the transverse coordinates. -/
theorem adaptive_formula (ht : Ergodic T μ) (hi : Continuous T.symm)
    {m : ℕ} {π : X → Fin m → ℝ} {K J L : ℝ≥0}
    (hT : LipschitzWith L T) (hπ : LipschitzWith K π) (hj : AntilipschitzWith J π)
    (hs : 0 < s) {c ψ : X → ℝ} (hc : Measurable c) (hn : ∀ x, 0 ≤ c x)
    (hd : ∃ D : ℝ, ∀ x, |c (T x) - c x| ≤ D) (hψ : Integrable ψ μ)
    (hlip : ∀ᵐ x ∂μ, ∀ y ∈ U, y ∈ leaf T s x →
      |c x - c y| ≤ Real.exp (ψ x) * dist x y)
    (hρ : ∀ x, (J:ℝ) / 2 ^ ⌊c x⌋₊ ≤ ρ x) :
    ∃ a : X → ℕ × (Fin m → ℤ), Measurable a ∧ BoundedBranches T a ∧
      (∀ x y, a x = a y → dist x y ≤ ρ x) ∧ Realized μ T a U q τ χ rank s := by
  obtain ⟨a, ha, hbr, hsmall, hclear⟩ :=
    adaptive_observation G.invariant ht hi hT hπ hj hs hc hn hd hψ hlip hρ
  have hmesh := HasMesh.of_bilipschitz hπ hj (isCompact_range hπ.continuous).isBounded
  exact ⟨a, ha, hbr, hsmall, G.realize ht hi hmesh ha hbr hsmall hclear⟩

end Geometry
end LedrappierYoung.Recurrent
