import LedrappierYoung.BackwardFlag

/-!
# Local sections chosen after reading the current symbol

Each regular centre can have its own coordinate and prefactor on its
ball. No measurability in the centre is required. Choose just one centre
per occupied symbol. The observed past forces both points into that
centre's ball, and guarantees backward tracking at their own local radii.
-/

open MeasureTheory Set Metric SmoothDynamics.Subordinate SmoothDynamics.FastLeaves
open scoped NNReal

namespace LedrappierYoung.Recurrent

variable {X I : Type} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ X} {w : X → I} {U : Set X} {ρ : X → ℝ} {q : ℕ} {τ χ : ℕ → ℝ}
    {rank : ℕ → ℕ} {s : ℝ}

omit [MetricSpace X] [MeasurableSpace X] in
private theorem centres (w : X → I) (hu : U.Nonempty) :
    ∃ z : I → X, (∀ i, z i ∈ U) ∧ ∀ x ∈ U, w (z (w x)) = w x := by
  have h (i : I) : ∃ y ∈ U, (∃ x ∈ U, w x = i) → w y = i := by
    by_cases hi : ∃ x ∈ U, w x = i
    · obtain ⟨x, hx, he⟩ := hi
      exact ⟨x, hx, fun _ => he⟩
    exact ⟨hu.choose, hu.choose_spec, fun h => (hi h).elim⟩
  choose z hz he using h
  exact ⟨z, hz, fun x hx => he _ ⟨x, hx, rfl⟩⟩

/-- Separate local charts suffice, even when their coordinate choices
are unrelated on overlaps. -/
theorem glue_sections [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I]
    {m i : ℕ} {r σ f : ℝ} (hu : U.Nonempty) (hw : Measurable w)
    (hsmall : ∀ x y, w x = w y → dist x y ≤ ρ x)
    (h : ∀ z ∈ U, RateBand T (U ∩ closedBall z (ρ z)) (localPair T ρ τ (i+1)) m r σ f) :
    RateBand T U (relation T w τ (i+1)) m r σ f := by
  obtain ⟨z, hz, he⟩ := centres w hu
  have mem (x) (hx : x ∈ U) : x ∈ U ∩ closedBall (z (w x)) (ρ (z (w x))) := by
    exact ⟨hx, mem_closedBall.mpr (by rw [dist_comm]; exact hsmall _ _ (he x hx))⟩
  intro a b ha ha' hb hb'
  choose π C hm hπ hC hc hp using fun j : I => h (z j) (hz j) a b ha ha' hb hb'
  have hm' : Measurable (Function.uncurry π) := measurable_from_prod_countable_right hm
  have hC' : Measurable (Function.uncurry C) := measurable_from_prod_countable_right hC
  refine ⟨fun x => π (w x) x, fun x => C (w x) x, hm'.comp (hw.prodMk measurable_id),
    fun x => hπ _ _, hC'.comp (hw.prodMk measurable_id), fun x => hc _ _, ?_⟩
  intro x hx y hy hxy
  have hsame : w x = w y := congrFun hxy.1 0
  simp only [← hsame]
  exact hp (w x) x (mem _ hx) y (hsame.symm ▸ mem _ hy)
    ⟨tracks_of_past hsmall hxy.1, hxy.2⟩

/-- A patchwise criterion prior to any choice of observation. Each
error exponent is uniform across patches at its own level. -/
structure LocalSections (μ : Measure X) (T : X ≃ X) (U : Set X) (ρ : X → ℝ)
    (q : ℕ) (τ χ : ℕ → ℝ) (rank : ℕ → ℕ) : Prop where
  measurable : MeasurableSet U
  full : ∀ᵐ x ∂μ, x ∈ U
  invariant : ∀ x, T x ∈ U ↔ x ∈ U
  nonempty : 1 ≤ q
  top : ∀ x y, dist (T x) (T y) ≤ Real.exp (τ 0) * dist x y
  gap : ∀ i, i < q → max 0 (τ (i+1)) < χ (i+1)
  patches : ∀ i, i < q → χ (i+1) < τ i ∧ ∃ f > τ i, ∀ z ∈ U,
    RateBand T (U ∩ closedBall z (ρ z)) (localPair T ρ τ (i+1)) (rank (i+1)) (χ (i+1)) (τ i) f
  terminal : ∃ K : Set X, MeasurableSet K ∧ 0 < μ K ∧
    ∀ x ∈ K, x ∈ U → ∀ y ∈ U, Tracks T ρ x y → y ∈ leaf T (τ q) x

namespace LocalSections

variable [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure μ]
    (G : LocalSections μ T U ρ q τ χ rank)
include G

theorem realize [MeasurableSpace I] [StandardBorelSpace I] [Countable I]
    (ht : Ergodic T μ) (hi : Continuous T.symm) (hmesh : HasMesh X)
    (hw : Measurable w) (hbr : BoundedBranches T w)
    (hsmall : ∀ x y, w x = w y → dist x y ≤ ρ x) (hclear : ClearPast μ T w U s) :
    Realized μ T w U q τ χ rank s := by
  have H : BackwardFlag μ T w U q τ χ rank := by
    refine ⟨G.measurable, G.full, G.invariant, G.top, G.gap, ?_⟩
    intro i hi
    obtain ⟨hχ, f, hf, h⟩ := G.patches i hi
    exact ⟨hχ, f, hf, glue_sections G.full.exists hw hsmall h⟩
  obtain ⟨K, hK, hk, hend⟩ := G.terminal
  exact H.realize ht hi hw hbr G.nonempty ⟨K, hK, hk, fun x hx hu y hy he =>
    hend x hx hu y hy (tracks_of_past hsmall he)⟩ hmesh hclear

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

end LocalSections
end LedrappierYoung.Recurrent
