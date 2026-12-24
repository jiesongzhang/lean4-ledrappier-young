import LedrappierYoung.TrackingDelay
import LedrappierYoung.ControlShift
import LedrappierYoung.PastRepresentative

/-!
# Pulling local transverse coordinates back from a variable time

One measurable representative of the past fixes the delay for its
entire fibre. On the piece with delay n, apply the chart to points
shifted n steps into the past and then pull its coordinate back.
-/

open MeasureTheory Set Filter SmoothDynamics.FastLeaves SmoothDynamics.Subordinate
open scoped Topology

namespace LedrappierYoung.Recurrent

variable {X I : Type} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ X} {w : X → I} {U Y : Set X} {ρ C : X → ℝ}
    {a b f s ζ τ χ σ : ℝ} {m : ℕ}

/-- A comparison at one precision on a fixed set. -/
def ControlAt (T : X ≃ X) (U : Set X) (pairs : X → X → Prop) (m : ℕ) (a b f : ℝ) : Prop :=
  ∃ (π : X → Fin m → ℝ) (L : X → ℝ), Measurable π ∧ (∀ x, ‖π x‖ ≤ 1) ∧
    Measurable L ∧ (∀ x, 1 ≤ L x) ∧ ∀ x ∈ U, ∀ y ∈ U, pairs x y →
      BackwardControl T x y (dist (π x) (π y)) a b f (L x)

variable [CompactSpace X] {pairs : X → X → Prop}

theorem ControlAt.pullback {N : X → ℕ}
    (hT : Measurable T.symm)
    (hi : ∃ L : ℝ, 0 < L ∧ ∀ x y, dist (T.symm x) (T.symm y) ≤ L * dist x y)
    (ha : 0 < a) (hb : 0 < b) (hf : 0 < f)
    (hN : Measurable N) (hs : ∀ x y, pairs x y → N x = N y)
    (hc : ∀ n : ℕ, ControlAt T {x | T^[n] x ∈ U ∧ N (T^[n] x) = n}
      (fun x y => pairs (T^[n] x) (T^[n] y)) m a b f) :
    ControlAt T U pairs m a b f := by
  choose π L hm hπ hL hl hp using hc
  obtain ⟨H, hH, h⟩ := BackwardControl.of_shift hi ha hb hf
  let P (n : ℕ) (x : X) := π n (T.symm^[n] x)
  let M (n : ℕ) (x : X) := H n (L n (T.symm^[n] x))
  have hP : Measurable (Function.uncurry P) :=
    measurable_from_prod_countable_right fun n => (hm n).comp (hT.iterate n)
  have hM : Measurable (Function.uncurry M) :=
    measurable_from_prod_countable_right fun n => (hH n).comp ((hL n).comp (hT.iterate n))
  refine ⟨fun x => P (N x) x, fun x => M (N x) x,
    hP.comp (hN.prodMk measurable_id), fun _ => hπ _ _, hM.comp (hN.prodMk measurable_id),
    fun _ => (h _ _ (hl _ _)).1, ?_⟩
  intro x hx y hy hxy
  dsimp only
  rw [← hs x y hxy]
  have hinv := (show Function.LeftInverse T T.symm from T.apply_symm_apply).iterate (N x)
  have hd : dist (P (N x) x) (P (N x) y) ≤ 2 :=
    (dist_le_norm_add_norm _ _).trans ((add_le_add (hπ _ _) (hπ _ _)).trans (by norm_num))
  refine (h (N x) _ (hl _ _)).2 _ _ _ dist_nonneg hd (hp _ _ ?_ _ ?_ ?_)
  · exact show T^[N x] (T.symm^[N x] x) ∈ U ∧ N (T^[N x] (T.symm^[N x] x)) = N x by
      rw [hinv x]; exact ⟨hx, rfl⟩
  · exact show T^[N x] (T.symm^[N x] y) ∈ U ∧ N (T^[N x] (T.symm^[N x] y)) = N x by
      rw [hinv y]; exact ⟨hy, (hs x y hxy).symm⟩
  · dsimp only
    rw [hinv x, hinv y]
    exact hxy

variable [BorelSpace X] [MeasurableSpace I] [StandardBorelSpace I] [Countable I]
    [IsProbabilityMeasure μ]

/-- A single precision needs no regularity of the tracking radius across
a leaf. All points sharing a past are compared to one regular orbit. -/
theorem LocalControl.on_past (L : LocalControl μ T m τ a b f ζ)
    (ht : Measurable T) (hbwd : Measurable T.symm)
    (hi : ∃ M : ℝ, 0 < M ∧ ∀ x y, dist (T.symm x) (T.symm y) ≤ M * dist x y)
    (hw : Measurable w) (hd : PastDecay μ T w s)
    (hs : ζ < s) (ha : 0 < a) (hb : 0 < b) (hf : 0 < f)
    (hp : ∀ x y, pairs x y → past T w x = past T w y ∧ y ∈ leaf T τ x) :
    ∃ V : Set X, MeasurableSet V ∧ (∀ᵐ x ∂μ, x ∈ V) ∧ ControlAt T V pairs m a b f := by
  obtain ⟨U, C, hu, hfull, hC, hc, hdec⟩ := hd
  obtain ⟨Y, ρ, hy, hyf, hyv, hm, hρ, hj, hlocal⟩ := L
  obtain ⟨z, hz, he, hzgood⟩ := past_representative hbwd hw (hu.inter hy) (hfull.and hyf)
  let V := {x | z x ∈ U ∩ Y ∧ past T w (z x) = past T w x}
  have hw' := measurable_past hbwd hw
  have hV : MeasurableSet V :=
    (hz (hu.inter hy)).inter (measurableSet_eq_fun (hw'.comp hz) hw')
  have hgood (x : X) (hx : x ∈ V) : z x ∈ U ∩ Y ∧ past T w (z x) = past T w x := hx
  obtain ⟨N, hN, htrack⟩ := tracking_delay hs hm hρ hj hC hc
  have hprev : MapsTo T.symm Y Y := by
    intro x hx
    rwa [← hyv, T.apply_symm_apply]
  have heq (x y) (h : pairs x y) := he x y (hp x y h).1
  refine ⟨V, hV, hzgood, ControlAt.pullback hbwd hi ha hb hf (hN.comp hz)
    (fun x y h => congrArg N (heq x y h)) ?_⟩
  intro n
  have htn := ht.iterate n
  have hinv := (show Function.LeftInverse T.symm T from T.symm_apply_apply).iterate n
  refine hlocal _ (fun x => T.symm^[n] (z (T^[n] x))) _
    ((htn hV).inter (measurableSet_eq_fun ((hN.comp hz).comp htn) measurable_const))
    ((hbwd.iterate n).comp (hz.comp htn)) ?_ ?_ ?_ ?_
  · exact fun x hx => hprev.iterate n (hgood _ hx.1).1.2
  · intro x hx
    obtain ⟨h₁, h₂⟩ := hgood _ hx.1
    have h := htrack _ _ (hdec _ h₁.1 _ h₂)
    have hn : N (z (T^[n] x)) = n := hx.2
    rw [hn, hinv x] at h
    exact h
  · exact fun _ _ _ _ h => congrArg (T.symm^[n]) (heq _ _ h)
  · intro x _ y _ h
    have hh := leaf_shift (hp (T^[n] x) (T^[n] y) h).2 n
    rw [hinv x, hinv y] at hh
    exact hh

end LedrappierYoung.Recurrent
