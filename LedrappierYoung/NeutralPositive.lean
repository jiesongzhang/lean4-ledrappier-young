import LedrappierYoung.DelayedFlag

/-!
# Positive layers in the presence of a neutral direction

A single transverse chart at a fixed precision suffices for the positive
layers. Adjoin its value to the observation temporarily. The resulting
standard Borel past has exponential decay and agrees with the original
past on pairs in a common terminal fast leaf. Transfer the rate bands
back before invoking any entropy argument that needs a countable alphabet.
-/

open MeasureTheory Set SmoothDynamics.FastLeaves SmoothDynamics.Subordinate

namespace LedrappierYoung.Recurrent

variable {X I : Type} [MetricSpace X] [MeasurableSpace X] [MeasurableSpace I]
    {μ : Measure X} {T : X ≃ X} {w : X → I} {U : Set X}
    {a b s t ζ : ℝ} {q r : ℕ} {τ χ f : ℕ → ℝ} {m : ℕ → ℕ}

/-- Remember the chart value and membership in the regular set. Membership
is recorded so that decay holds for *every* point with the same new past
as a regular centre. Only the regular centre is assumed to be typical. -/
theorem ControlAt.decaying_refinement
    (hc : ControlAt T U (fun x y => past T w x = past T w y) r a b s)
    (hw : Measurable w) (hu : MeasurableSet U) (hf : ∀ᵐ x ∂μ, x ∈ U)
    (hinv : ∀ x, T x ∈ U ↔ x ∈ U) (hb : b ≤ t) (hs : t < s) :
    ∃ v : X → I × (Fin r → ℝ) × Bool, Measurable v ∧ PastDecay μ T v s ∧
      ∀ x ∈ U, ∀ y ∈ U, past T w x = past T w y → y ∈ leaf T t x →
        past T v x = past T v y := by
  classical
  obtain ⟨π, C, hm, _, hC, hc₁, h⟩ := hc
  let mark (x : X) : Bool := if x ∈ U then true else false
  have hmark : Measurable mark := Measurable.ite hu measurable_const measurable_const
  let v (x : X) := (w x, π x, mark x)
  refine ⟨v, hw.prodMk (hm.prodMk hmark), ⟨U, C, hu, hf, hC, hc₁, ?_⟩, ?_⟩
  · intro x hx y hxy n
    have he : v x = v y := congrFun hxy 0
    have hp : past T w x = past T w y := funext fun j =>
      congrArg Prod.fst (congrFun hxy j)
    have hm' : mark x = mark y := congrArg Prod.snd (congrArg Prod.snd he)
    have hy : y ∈ U := by
      by_contra hy
      simp [mark, hx, hy] at hm'
    have hπ : π x = π y := congrArg Prod.fst (congrArg Prod.snd he)
    simpa only [hπ, dist_self, mul_zero, zero_add] using (h x hx y hy hp).upper n
  · intro x hx y hy hp hleaf
    have hprev : MapsTo T.symm U U := by
      intro z hz
      rwa [← hinv, T.apply_symm_apply]
    funext n
    have hx' := hprev.iterate n hx
    have hy' := hprev.iterate n hy
    have hp' : past T w (T.symm^[n] x) = past T w (T.symm^[n] y) := by
      funext j
      simp only [past, ← Function.iterate_add_apply]
      exact congrFun hp (j + n)
    have hπ := dist_eq_zero.mp (((h _ hx' _ hy' hp').zero_iff (hc₁ _) dist_nonneg hb hs).mpr
      (leaf_shift hleaf n))
    have hm' : mark (T.symm^[n] x) = mark (T.symm^[n] y) := by simp [mark, hx', hy']
    exact Prod.ext (congrFun hp n) (Prod.ext hπ hm')

omit [MeasurableSpace I] in
/-- A refinement preserving pairs in the terminal fast leaf preserves the
comparison estimates for every finer level of the flag. -/
theorem BackwardFlag.of_refinement {J : Type} {v : X → J}
    (G : BackwardFlag μ T v U q τ χ m)
    (hagree : ∀ x ∈ U, ∀ y ∈ U, past T w x = past T w y → y ∈ leaf T (τ q) x →
      past T v x = past T v y) :
    BackwardFlag μ T w U q τ χ m := by
  have order (i j : ℕ) (hij : i ≤ j) (hj : j ≤ q) : τ j ≤ τ i := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih =>
      exact (G.interlace j hj).le.trans (ih (Nat.le_of_succ_le hj))
  refine ⟨G.measurable, G.full, G.invariant, G.top, G.gap, ?_⟩
  intro i hq
  obtain ⟨hχ, g, hg, hband⟩ := G.bands i hq
  refine ⟨hχ, g, hg, ?_⟩
  intro u z hu₀ hu' hz hz'
  obtain ⟨π, C, hm, hp, hC, hc₁, h⟩ := hband u z hu₀ hu' hz hz'
  refine ⟨π, C, hm, hp, hC, hc₁, ?_⟩
  intro x hx y hy hxy
  exact h x hx y hy ⟨hagree x hx y hy hxy.1
    (leaf_antitone (order (i+1) q hq le_rfl) hxy.2), hxy.2⟩

variable [CompactSpace X] [BorelSpace X] [StandardBorelSpace I] [IsProbabilityMeasure μ]

/-- Recover the whole positive flag over the original observation. The
neutral coordinate need only distinguish the last positive level and
does not enter its entropy or that of any finer level. -/
theorem DelayedFlag.on_neutral (H : DelayedFlag μ T q τ χ f m ζ)
    (ht : Ergodic T μ) (hb : Continuous T.symm)
    (hi : ∃ M : ℝ, 0 < M ∧ ∀ x y, dist (T.symm x) (T.symm y) ≤ M * dist x y)
    (hw : Measurable w) (hu : MeasurableSet U) (hf : ∀ᵐ x ∂μ, x ∈ U)
    (hinv : ∀ x, T x ∈ U ↔ x ∈ U)
    (hc : ControlAt T U (fun x y => past T w x = past T w y) r a b s)
    (hcut : b ≤ τ q) (hfast : τ q < s) (hs : ζ < s) :
    ∃ V : Set X, V ⊆ U ∧ BackwardFlag μ T w V q τ χ m := by
  obtain ⟨v, hv, hd, hagree⟩ := hc.decaying_refinement hw hu hf hinv hcut hfast
  obtain ⟨V, hsub, G⟩ := H.on_past ht hb hi hv hd hs hu hf
  exact ⟨V, hsub, G.of_refinement fun x hx y hy => hagree x (hsub hx) y (hsub hy)⟩

end LedrappierYoung.Recurrent
