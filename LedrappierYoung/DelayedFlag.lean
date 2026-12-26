import LedrappierYoung.CommonBand
import LedrappierYoung.BackwardFlag

/-!
# A single observed past for all Lyapunov bands

One observation ensures exponential contraction of past fibres. Each
level and precision may use its own local charts. We only intersect
domains of validity of the transported inequalities, never the balls
on which those local charts are defined.
-/

open MeasureTheory Set Filter SmoothDynamics.FastLeaves SmoothDynamics.Subordinate
open InvariantGraphs InvariantGraphs.LedrappierYoung ErgodicTheory.Entropy
open scoped Topology NNReal

namespace LedrappierYoung.Recurrent

variable {X I : Type} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ X} {w : X → I} {U V : Set X} {s ζ : ℝ}
    {q : ℕ} {τ χ f : ℕ → ℝ} {m : ℕ → ℕ}

/-- The fast error rates and cutoffs interlace, while the tracking
radius may depend on the level and all three rates. -/
structure DelayedFlag (μ : Measure X) (T : X ≃ X) (q : ℕ)
    (τ χ f : ℕ → ℝ) (m : ℕ → ℕ) (ζ : ℝ) : Prop where
  top : ∀ x y, dist (T x) (T y) ≤ Real.exp (τ 0) * dist x y
  gap : ∀ i, i < q → max 0 (τ (i+1)) < χ (i+1)
  above : ∀ i, i < q → χ (i+1) < τ i
  margin : ∀ i, i < q → τ i < f i
  controls : ∀ i, i < q → ∀ a b : ℝ, max 0 (τ (i+1)) < a → a < χ (i+1) →
    χ (i+1) < b → b < τ i → LocalControl μ T (m (i+1)) (τ (i+1)) a b (f i) ζ

variable [CompactSpace X] [BorelSpace X] [MeasurableSpace I] [StandardBorelSpace I]
    [Countable I] [IsProbabilityMeasure μ]

omit [Countable I] in
theorem DelayedFlag.on_past (H : DelayedFlag μ T q τ χ f m ζ)
    (ht : Ergodic T μ) (hb : Continuous T.symm)
    (hi : ∃ M : ℝ, 0 < M ∧ ∀ x y, dist (T.symm x) (T.symm y) ≤ M * dist x y)
    (hw : Measurable w) (hd : PastDecay μ T w s) (hs : ζ < s)
    (hu : MeasurableSet U) (hf : ∀ᵐ x ∂μ, x ∈ U) :
    ∃ V : Set X, V ⊆ U ∧ BackwardFlag μ T w V q τ χ m := by
  have level (i : Fin q) := hd.band ht.measurable hb.measurable hi hw hs
    (pairs := relation T w τ (i.val+1)) (fun _ _ h => h)
    (H.gap _ i.isLt) (H.above _ i.isLt) (H.margin _ i.isLt) (H.controls _ i.isLt)
  choose W hW hwf hwc using level
  let S : X ≃ᵐ X := ⟨T, ht.measurable, hb.measurable⟩
  have hg : ∀ᵐ x ∂μ, x ∈ U ∩ ⋂ i, W i :=
    hf.and ((ae_all_iff.mpr hwf).mono fun _ h => mem_iInter.mpr h)
  obtain ⟨V, hV, hv, hsub, hinv⟩ := invariant_core (T := T) ht.toMeasurePreserving
    (ht.toMeasurePreserving.symm S) (hu.inter (MeasurableSet.iInter hW)) hg
  refine ⟨V, hsub.trans inter_subset_left, hV, hv, hinv, H.top, H.gap, ?_⟩
  intro i hi
  let j : Fin q := ⟨i,hi⟩
  have hj : V ⊆ W j := fun _ hx => mem_iInter.mp (hsub hx).2 j
  obtain ⟨hχ, t, ht', h⟩ := hwc j
  refine ⟨hχ, t, ht', ?_⟩
  intro a b ha ha' hb hb'
  obtain ⟨π,L,hπ,hp,hL,hl,hp'⟩ := h a b ha ha' hb hb'
  exact ⟨π,L,hπ,hp,hL,hl,fun x hx y hy => hp' x (hj hx) y (hj hy)⟩

/-- The terminal test uses only a positive-measure contraction block.
The hyperbolic application below will take a negative final cutoff. -/
theorem DelayedFlag.formula (H : DelayedFlag μ T q τ χ f m ζ)
    (ht : Ergodic T μ) (hb : Continuous T.symm)
    (hi : ∃ M : ℝ, 0 < M ∧ ∀ x y, dist (T.symm x) (T.symm y) ≤ M * dist x y)
    (hw : Measurable w) (hbr : BoundedBranches T w)
    (hd : PastDecay μ T w s) (hs : ζ < s) (hu : MeasurableSet U) (hf : ∀ᵐ x ∂μ, x ∈ U)
    (hq : 1 ≤ q) (hend : τ q < s) (hmesh : HasMesh X) :
    ∃ V E L, V ⊆ U ∧ Tower μ T w V q τ χ E L ∧
      ∃ δ, FlagFormula μ T L q χ δ ∧
        ∀ i, i < q → δ (i+1) - δ i ≤ (m (i+1) : ℝ) := by
  obtain ⟨V, hsub, h⟩ := H.on_past ht hb hi hw hd hs hu hf
  have hterminal : TerminalBlock μ T w V (τ q) := by
    obtain ⟨W,C,hW,hfull,_,hc,hdec⟩ := hd
    have hμ : μ W = 1 := by
      rw [measure_congr (show W =ᵐ[μ] univ from hfull.mono fun x hx =>
        ⟨fun _ => trivial, fun _ => hx⟩), measure_univ]
    refine ⟨W, hW, hμ.symm ▸ zero_lt_one, ?_⟩
    intro x hx _ y _ he
    refine mem_iff_exp_bound.mpr ⟨s, hend, C x, zero_le_one.trans (hc _),
      Eventually.of_forall fun n => ?_⟩
    rw [mul_comm (-s)]
    exact hdec x hx y he n
  obtain ⟨E,L,hL,hδ⟩ := h.formula ht hb hw hbr hq hterminal hmesh
  exact ⟨V,E,L,hsub,hL,hδ⟩

end LedrappierYoung.Recurrent
