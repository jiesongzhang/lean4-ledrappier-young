import LedrappierYoung.NeutralGrid
import LedrappierYoung.DelayedFlag

/-!
# A positive flag over contracting pieces of an observed past

A joint label consisting of the grid past and its neutral coordinate
contracts exponentially on a conull set. The delayed chart argument uses
this label to choose reference orbits. All positive levels keep the same
observation. Entropy recovery is free to use other grids.
-/

open MeasureTheory Set Filter SmoothDynamics.FastLeaves SmoothDynamics.Subordinate
open InvariantGraphs InvariantGraphs.LedrappierYoung

namespace LedrappierYoung.Recurrent

variable {X I : Type} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ X} {w : X → I} {U : Set X} {t s ζ a b g v : ℝ}
    {q m : ℕ} {τ χ f : ℕ → ℝ} {rank : ℕ → ℕ}

/-- A measurable label cuts a past into exponentially contracting
pieces and is constant on fast pairs in that past. All comparisons
are relative to the same conull set. -/
def ContractingSlices (μ : Measure X) (T : X ≃ X) (w : X → I) (t s : ℝ) : Prop :=
  ∃ (V : Set X) (C : X → ℝ) (G : Label X), MeasurableSet V ∧ (∀ᵐ x ∂μ, x ∈ V) ∧
    Measurable C ∧ (∀ x, 1 ≤ C x) ∧
    (∀ x ∈ V, ∀ y ∈ V, past T w x = past T w y → y ∈ leaf T t x → G.l x = G.l y) ∧
    ∀ x ∈ V, ∀ y ∈ V, G.l x = G.l y → ∀ n : ℕ,
      dist (T.symm^[n] x) (T.symm^[n] y) ≤ C x * scale (-s) n

/-- One choice of a neutral band narrower than the cutoff suffices for
all positive levels. Its coordinate serves only to select references. -/
theorem NeutralGrids.slices (H : NeutralGrids μ T t m) (ht : 0 < t)
    (hi : Measurable T.symm) :
    ∃ (d : ℕ) (w : X → ℕ × (Fin d → ℤ)) (s : ℝ), Measurable w ∧ BoundedBranches T w ∧
      t < s ∧ ContractingSlices μ T w t s := by
  obtain ⟨s, hs, H⟩ := H
  have hts := (max_lt_iff.mp hs).2
  obtain ⟨ε, hε, he⟩ := exists_between ht
  obtain ⟨d, w, V, hw, hbr, hV, hv, π, C, hm, _, hC, h₁, hc⟩ := H ε hε (he.trans hts)
  let G : Label X := ⟨(ℕ → ℕ × (Fin d → ℤ)) × (Fin m → ℝ), inferInstance,
    inferInstance, fun x => (past T w x, π x), (measurable_past hi hw).prodMk hm⟩
  refine ⟨d, w, s, hw, hbr, hts, V, C, G, hV, hv, hC, h₁, ?_, ?_⟩
  · intro x hx y hy hxy hl
    have h := (hc x hx y hy hxy).zero_iff (h₁ x) dist_nonneg he.le hts
    exact Prod.ext hxy (dist_eq_zero.mp (h.mpr hl))
  · intro x hx y hy heq n
    change (past T w x, π x) = (past T w y, π y) at heq
    obtain ⟨hxy, hπ⟩ := Prod.mk.inj heq
    simpa only [hπ, dist_self, mul_zero, zero_add] using (hc x hx y hy hxy).upper n

variable [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure μ]

/-- Choose one regular point in each contracting piece and transport a
chart from a time in its past. The delay need only be constant on that piece. -/
theorem LocalControl.on_slices (H : LocalControl μ T m v a b g ζ)
    (ht : Measurable T) (hbwd : Measurable T.symm)
    (hi : ∃ M : ℝ, 0 < M ∧ ∀ x y, dist (T.symm x) (T.symm y) ≤ M * dist x y)
    (D : ContractingSlices μ T w t s) (hs : ζ < s) (htv : t ≤ v)
    (ha : 0 < a) (hb : 0 < b) (hg : 0 < g) :
    ∃ V : Set X, MeasurableSet V ∧ (∀ᵐ x ∂μ, x ∈ V) ∧
      ControlAt T V (fun x y => past T w x = past T w y ∧ y ∈ leaf T v x) m a b g := by
  obtain ⟨U, C, G, hu, hfull, hC, hc, hsame, hdec⟩ := D
  obtain ⟨Y, ρ, hy, hyf, hyv, hm, hρ, hj, hlocal⟩ := H
  obtain ⟨z₀, hz₀, hzgood⟩ := ae_section G.meas (hu.inter hy) (hfull.and hyf)
  let z := z₀ ∘ G.l
  have hz : Measurable z := hz₀.comp G.meas
  let V := {x | x ∈ U ∧ z x ∈ U ∩ Y ∧ G.l (z x) = G.l x}
  have hV : MeasurableSet V :=
    hu.inter ((hz (hu.inter hy)).inter (measurableSet_eq_fun (G.meas.comp hz) G.meas))
  have hgood (x : X) (hx : x ∈ V) : x ∈ U ∧ z x ∈ U ∩ Y ∧ G.l (z x) = G.l x := hx
  obtain ⟨N, hN, htrack⟩ := tracking_delay hs hm hρ hj hC hc
  have hprev : MapsTo T.symm Y Y := by
    intro x hx
    rwa [← hyv, T.apply_symm_apply]
  let pairs := fun x y => G.l x = G.l y ∧ y ∈ leaf T v x
  have heq (x y) (h : pairs x y) : z x = z y := congrArg z₀ h.1
  have hctrl : ControlAt T V pairs m a b g := by
    refine ControlAt.pullback hbwd hi ha hb hg (hN.comp hz)
      (fun x y h => congrArg N (heq x y h)) ?_
    intro n
    have htn := ht.iterate n
    have hinv := (show Function.LeftInverse T.symm T from T.symm_apply_apply).iterate n
    refine hlocal _ (fun x => T.symm^[n] (z (T^[n] x))) _
      ((htn hV).inter (measurableSet_eq_fun ((hN.comp hz).comp htn) measurable_const))
      ((hbwd.iterate n).comp (hz.comp htn)) ?_ ?_ ?_ ?_
    · exact fun x hx => hprev.iterate n (hgood _ hx.1).2.1.2
    · intro x hx
      obtain ⟨hxU, h₁, h₂⟩ := hgood _ hx.1
      have h := htrack _ _ (hdec _ h₁.1 _ hxU h₂)
      have hn : N (z (T^[n] x)) = n := hx.2
      rw [hn, hinv x] at h
      exact h
    · exact fun _ _ _ _ h => congrArg (T.symm^[n]) (heq _ _ h)
    · intro x _ y _ h
      have hh := leaf_shift (show T^[n] y ∈ leaf T v (T^[n] x) from h.2) n
      rw [hinv x, hinv y] at hh
      exact hh
  obtain ⟨π, L, hπ, hp, hL, hl, h⟩ := hctrl
  refine ⟨V, hV, hfull.and hzgood, π, L, hπ, hp, hL, hl, ?_⟩
  intro x hx y hy hxy
  exact h x hx y hy ⟨hsame x (hgood x hx).1 y (hgood y hy).1 hxy.1
    (leaf_antitone htv hxy.2), hxy.2⟩

/-- Every relation in the flag refines the contracting slices. The
common conull set is obtained only after the chart pullbacks. -/
theorem DelayedFlag.on_slices (H : DelayedFlag μ T q τ χ f rank ζ)
    (ht : Ergodic T μ) (hb : Continuous T.symm)
    (hi : ∃ M : ℝ, 0 < M ∧ ∀ x y, dist (T.symm x) (T.symm y) ≤ M * dist x y)
    (D : ContractingSlices μ T w (τ q) s) (hs : ζ < s)
    (hu : MeasurableSet U) (hf : ∀ᵐ x ∂μ, x ∈ U) :
    ∃ V : Set X, V ⊆ U ∧ BackwardFlag μ T w V q τ χ rank := by
  have hmono (i : ℕ) (hi : i ≤ q) : τ q ≤ τ i :=
    Nat.decreasingInduction' (motive := fun j => τ q ≤ τ j)
      (fun j hj _ h => h.trans ((max_lt_iff.mp (H.gap j hj)).2.trans (H.above j hj)).le)
      hi le_rfl
  have level (i : Fin q) : ∃ V : Set X, MeasurableSet V ∧ (∀ᵐ x ∂μ, x ∈ V) ∧
      Band T V (relation T w τ (i.val+1)) (rank (i.val+1)) (χ (i.val+1)) (τ i.val) := by
    have hχ := (max_lt_iff.mp (H.gap _ i.isLt)).1
    obtain ⟨V, hm, hv, h⟩ := common_band (μ := μ) (σ := τ i.val)
      (pairs := relation T w τ (i.val+1)) (H.gap _ i.isLt) (fun a b ha ha' hb' hb'' =>
        (H.controls _ i.isLt a b ha ha' hb' hb'').on_slices ht.measurable hb.measurable hi D hs
          (hmono _ i.isLt) (max_lt_iff.mp ha).1 (hχ.trans hb')
          ((hχ.trans (H.above _ i.isLt)).trans (H.margin _ i.isLt)))
    exact ⟨V, hm, hv, H.above _ i.isLt, f i.val, H.margin _ i.isLt, h⟩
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

/-- A positive flag with a neutral terminal band. No condition is
placed on the entropy or diameter of the entire grid past. -/
theorem DelayedFlag.formula_of_neutral_grids (H : DelayedFlag μ T q τ χ f rank (τ q))
    (ht : Ergodic T μ) (hb : Continuous T.symm)
    (hi : ∃ M : ℝ, 0 < M ∧ ∀ x y, dist (T.symm x) (T.symm y) ≤ M * dist x y)
    (hu : MeasurableSet U) (hf : ∀ᵐ x ∂μ, x ∈ U) (hq : 1 ≤ q) (htau : 0 < τ q)
    (hmesh : HasMesh X) (hn : NeutralGrids μ T (τ q) m) :
    ∃ (d : ℕ) (w : X → ℕ × (Fin d → ℤ)) (V E : Set X) (A : ℕ → Label X) (δ : ℕ → ℝ),
      Measurable w ∧ BoundedBranches T w ∧ V ⊆ U ∧ Tower μ T w V q τ χ E A ∧
      FlagFormula μ T A q χ δ ∧ ∀ i, i < q → δ (i+1) - δ i ≤ (rank (i+1) : ℝ) := by
  obtain ⟨d, w, s, hw, hbr, hs, D⟩ := hn.slices htau hb.measurable
  obtain ⟨V, hsub, H'⟩ := H.on_slices ht hb hi D hs hu hf
  obtain ⟨E, A, hA⟩ := H'.data.exists_tower ht hb hw
  obtain ⟨δ, hδ, hr⟩ := hA.formula_of_neutral_grids ht hw hbr hq hn hmesh H'.mixed
  exact ⟨d, w, V, E, A, δ, hw, hbr, hsub, hA, hδ, hr⟩

variable [MeasurableSpace I] [StandardBorelSpace I]

/-- A prescribed observation with just one positive gap already yields
a measurable label and a contracting slice at almost every centre. -/
theorem Blocks.slices {r : ℝ} (H : Blocks μ T w univ t r) (ht : 0 < t) (hr : t < r)
    (hb : Continuous T.symm) (hi : Ergodic T.symm μ) (hw : Measurable w) :
    ∃ s > t, ContractingSlices μ T w t s := by
  have hgap := max_lt (ht.trans hr) hr
  obtain ⟨c, hcm, V, hV, hv, hcode⟩ := H.code hgap hb hi hw MeasurableSet.univ
    (ae_of_all _ (fun _ => trivial)) (fun _ => Iff.rfl)
  obtain ⟨s, hs, hs'⟩ := exists_between hgap
  obtain ⟨K, C, hK, hk, hc, h⟩ := H s hs hs'
  let R := fun x y => past T w x = past T w y ∧ y ∈ leaf T t x
  have hback (x y) (hxy : R x y) : R (T.symm x) (T.symm y) :=
    ⟨funext fun n => congrFun hxy.1 (n+1), mem_symm_apply_iff.mpr hxy.2⟩
  obtain ⟨B, hB, hdec⟩ := return_envelope hi hback hK hk (max_lt_iff.mp hs).1 hc
    (fun x hx y hxy => h x hx trivial y trivial hxy.1 hxy.2)
  obtain ⟨N, hN, hm, hn⟩ := exists_measurable_superset_of_null (ae_iff.mp hdec)
  let G : Label X := ⟨ℕ → ℕ → Bool, inferInstance, inferInstance, c, hcm⟩
  refine ⟨s, (max_lt_iff.mp hs).2, V ∩ Nᶜ, fun x => max 1 (B x), G, hV.inter hm.compl,
    hv.and (measure_eq_zero_iff_ae_notMem.mp hn), measurable_const.max hB,
    fun _ => le_max_left _ _, ?_, ?_⟩
  · exact fun x hx y hy he hl => (hcode x hx.1 y hy.1).mpr ⟨he, hl⟩
  · intro x hx y hy he n
    have hgood := not_not.mp (mt (@hN x) hx.2)
    exact (hgood y ((hcode x hx.1 y hy.1).mp he) n).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (scale_pos _ _).le)

/-- Version with a prescribed observation. Only the last fast relation
needs an initial block estimate. This leaves the choice of an observation
with leafwise clearance independent of the neutral grids. -/
theorem DelayedFlag.formula_of_neutral_blocks [Countable I]
    (H : DelayedFlag μ T q τ χ f rank (τ q))
    (ht : Ergodic T μ) (hb : Continuous T.symm)
    (hi : ∃ M : ℝ, 0 < M ∧ ∀ x y, dist (T.symm x) (T.symm y) ≤ M * dist x y)
    (hw : Measurable w) (hbr : BoundedBranches T w)
    (hu : MeasurableSet U) (hf : ∀ᵐ x ∂μ, x ∈ U)
    (hq : 1 ≤ q) (htau : 0 < τ q) {r : ℝ} (hr : τ q < r)
    (hB : Blocks μ T w univ (τ q) r) (hmesh : HasMesh X) (hn : NeutralGrids μ T (τ q) m) :
    ∃ V E A, V ⊆ U ∧ Tower μ T w V q τ χ E A ∧
      ∃ δ, FlagFormula μ T A q χ δ ∧ ∀ i, i < q → δ (i+1) - δ i ≤ (rank (i+1) : ℝ) := by
  let S : X ≃ᵐ X := ⟨T, ht.measurable, hb.measurable⟩
  obtain ⟨s, hs, D⟩ := hB.slices htau hr hb (Ergodic.symm (e := S) ht) hw
  obtain ⟨V, hsub, H'⟩ := H.on_slices ht hb hi D hs hu hf
  obtain ⟨E, A, hA⟩ := H'.data.exists_tower ht hb hw
  exact ⟨V, E, A, hsub, hA, hA.formula_of_neutral_grids ht hw hbr hq hn hmesh H'.mixed⟩

end LedrappierYoung.Recurrent
