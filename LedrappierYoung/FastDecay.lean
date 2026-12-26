import LedrappierYoung.WeightedWindows
import LedrappierYoung.NeutralPositive

/-!
# From decay inside the last fast leaf to the positive flag

Code the intersection of a past fibre and a terminal fast leaf on an
invariant conull set. Refining the observation by this code gives decay
on entire past fibres. Every positive level uses pairs that already
agree on the new code at all backward times.
-/

open MeasureTheory Set SmoothDynamics.FastLeaves SmoothDynamics.Subordinate

namespace LedrappierYoung.Recurrent

variable {X I : Type} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : X ≃ X} {w : X → I} {U : Set X}
    {b s ζ : ℝ} {q : ℕ} {τ χ f : ℕ → ℝ} {m : ℕ → ℕ}

/-- A bounded piece of the prefactor suffices for every slower rate.
The comparison point need not belong to the regular set. -/
theorem FastDecay.blocks (hd : FastDecay μ T w b s) : Blocks μ T w univ b s := by
  obtain ⟨A, C, hA, ha, hC, _, hdec⟩ := hd
  obtain ⟨K, M, hK, hk, hM, hbound⟩ := bounded_piece (μ := μ) hC zero_lt_one
  have hk' : 0 < μ K := by
    by_contra! hz
    have hzero : μ K = 0 := nonpos_iff_eq_zero.mp hz
    rw [measureReal_def, measure_compl hK (measure_ne_top _ _), hzero,
      tsub_zero, measure_univ, ENNReal.toReal_one] at hk
    exact lt_irrefl _ hk
  have he : K ∩ A =ᵐ[μ] K := ha.mono fun _ hx => by simp [hx]
  have hpos := zero_lt_one.trans_le hM
  intro r _ hr
  refine ⟨K ∩ A, M, hK.inter hA, hk'.trans_eq (measure_congr he).symm, hpos, ?_⟩
  intro x hx _ y _ hp hl n
  have hscale : scale (-s) n ≤ scale (-r) n := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (neg_le_neg hr.le) (Nat.cast_nonneg _))
  exact (hdec x hx.2 y hp hl n).trans
    (mul_le_mul (hbound x hx.1) hscale (scale_pos _ _).le hpos.le)

variable [CompactSpace X] [BorelSpace X] [MeasurableSpace I] [StandardBorelSpace I]

/-- A terminal fast estimate gives all positive bands over the original
observation. The auxiliary code singles out every point off the invariant
core, so its past fibres satisfy the decay estimate for all partners. -/
theorem DelayedFlag.on_fast (H : DelayedFlag μ T q τ χ f m ζ)
    (ht : Ergodic T μ) (hb : Continuous T.symm)
    (hi : ∃ M : ℝ, 0 < M ∧ ∀ x y, dist (T.symm x) (T.symm y) ≤ M * dist x y)
    (hw : Measurable w) (hd : FastDecay μ T w (τ q) s) (hτ : 0 < τ q) (hs₀ : τ q < s)
    (hs : ζ < s) (hu : MeasurableSet U) (hf : ∀ᵐ x ∂μ, x ∈ U) :
    ∃ V : Set X, V ⊆ U ∧ BackwardFlag μ T w V q τ χ m := by
  let S : X ≃ᵐ X := ⟨T, ht.measurable, hb.measurable⟩
  have hr : Ergodic T.symm μ := Ergodic.symm (e := S) ht
  have hgap := max_lt (hτ.trans hs₀) hs₀
  obtain ⟨c, hc, W, hW, hwf, hcode⟩ := hd.blocks.code hgap hb hr hw
    MeasurableSet.univ (ae_of_all _ fun _ => mem_univ _) (fun _ => Iff.rfl)
  obtain ⟨A, C, hA, ha, hC, hc₁, hdec⟩ := hd
  obtain ⟨E, hE, he, hsub, hinv⟩ := invariant_core (T := T) ht.toMeasurePreserving
    hr.toMeasurePreserving (hu.inter (hA.inter hW)) (hf.and (ha.and hwf))
  have : Nonempty X := ⟨he.exists.choose⟩
  obtain ⟨L, hL⟩ := restrict_code (T := T) (a := w) (τ := τ q) hc hE (fun x hx y hy =>
    hcode x (hsub hx).2.2 y (hsub hy).2.2)
  have hp : PastDecay μ T L.l s := by
    refine ⟨E, C, hE, he, hC, hc₁, ?_⟩
    intro x hx y hxy
    have heq : L.l x = L.l y := congrFun hxy 0
    have hpair : past T w x = past T w y ∧ y ∈ leaf T (τ q) x := by
      rcases (hL x y).mp heq with rfl | ⟨_, _, ho, hl⟩
      · exact ⟨rfl, mem_self ..⟩
      · exact ⟨ho, hl⟩
    exact hdec x (hsub hx).2.1 y hpair.1 hpair.2
  obtain ⟨V, hv, G⟩ := H.on_past ht hb hi L.meas hp hs hE he
  refine ⟨V, fun _ hx => (hsub (hv hx)).1, G.of_refinement ?_⟩
  intro x hx y hy ho hl
  have hprev : MapsTo T.symm E E := by
    intro z hz
    rwa [← hinv, T.apply_symm_apply]
  funext n
  apply (hL (T.symm^[n] x) (T.symm^[n] y)).mpr
  refine Or.inr ⟨hprev.iterate n (hv hx), hprev.iterate n (hv hy), ?_, leaf_shift hl n⟩
  funext j
  simp only [past, ← Function.iterate_add_apply]
  exact congrFun ho (j + n)

end LedrappierYoung.Recurrent
