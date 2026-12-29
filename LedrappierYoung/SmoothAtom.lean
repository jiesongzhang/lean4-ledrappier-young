import LedrappierYoung.SmoothPlaque
import LedrappierYoung.RiemannianFormula

/-!
# Smooth representatives of fast atoms

A fast label may have exceptional points in its atoms. The comparison
is made on a common invariant set of full measure. The regularity and
tracking estimates hold on their entire parameter domains.
-/

noncomputable section

open Metric Filter MeasureTheory ErgodicTheory Manifold Bundle Set SmoothDynamics.Frame
open InvariantGraphs SmoothDynamics.FastLeaves
open scoped Topology Matrix.Norms.L2Operator

namespace LedrappierYoung

open Recurrent

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," X ")" => (fun x : X => TangentSpace I(d) x)

section
variable {d m : ℕ} {X : Type} [MetricSpace X] [ChartedSpace V(d) X] [IsManifold I(d) 1 X]
    {T : X ≃ X} {W : ∀ x : X, Submodule ℝ (TangentSpace I(d) x)}
    {t : ℝ} {x : X} {j : V(m) → X}

theorem SmoothPlaque.tracking (H : SmoothPlaque T W x t j) :
    ∃ B : ℝ, 0 < B ∧ ∀ s, ‖s‖ ≤ 1 → ∀ n : ℕ,
      dist (T.symm^[n] x) (T.symm^[n] (j s)) ≤ B * scale (-t) n := by
  obtain ⟨B, _, hB, _, hb⟩ := H.bounds
  refine ⟨B, hB, fun s hs n => ?_⟩
  have h := (hb 0 (by simp) s hs).2 n
  rw [H.centre, dist_zero_left] at h
  exact h.trans (mul_le_of_le_one_right (mul_pos hB (scale_pos _ _)).le hs)

/-- A faster family with a common tracking constant lies in the plaque
locally. This condition is independent of any full-measure set or label. -/
def CapturesAt {S : Type} [NormedAddCommGroup S] {X : Type} [MetricSpace X]
    (T : X ≃ X) (x : X) (v : ℝ) (j : S → X) : Prop :=
  ∀ C : ℝ, 0 < C → ∀ᶠ y in 𝓝 x,
    (∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] y) ≤ C * scale (-v) n) →
      ∃ s, ‖s‖ ≤ 1 ∧ j s = y

variable [MeasurableSpace X] {L : Label X} {Y Z : Set X} {χ : ℝ}

/-- Local equality relative to Y for arbitrarily small losses in the
contraction rate. The plaque and its size may depend on the loss. -/
def SmoothAtom (T : X ≃ X) (Y : Set X) (L : Label X) (χ : ℝ)
    (W : ∀ x : X, Submodule ℝ (TangentSpace I(d) x)) (x : X) : Prop :=
  ∀ r < χ, ∃ (t : ℝ) (j : V(Module.finrank ℝ (W x)) → X) (ρ : ℝ),
    max 0 r < t ∧ t < χ ∧ SmoothPlaque T W x t j ∧
    (∃ v, t < v ∧ v < χ ∧ CapturesAt T x v j) ∧ 0 < ρ ∧
    ∀ y ∈ Y, dist x y < ρ → (L.l x = L.l y ↔ ∃ s, ‖s‖ ≤ 1 ∧ j s = y)

theorem SmoothAtom.mono (h : SmoothAtom T Y L χ W x) (hz : Z ⊆ Y) :
    SmoothAtom T Z L χ W x := by
  intro r hr
  obtain ⟨t, f, ρ, ht, ht', hf, hcap, hρ, he⟩ := h r hr
  exact ⟨t, f, ρ, ht, ht', hf, hcap, hρ, fun y hy => he y (hz hy)⟩

end

variable {d k : ℕ} {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [ChartedSpace V(d) X] [IsManifold I(d) 1 X] [RiemannianBundle TX(d,X)]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X}
    {a : Choice d X} {O : X → Set X} {B : ℝ} {U : Set X} {lam : Fin k → ℝ}
    {E : Fin k → X → Submodule ℝ V(d)} {rank : Finset (Fin k) → ℕ}

namespace RegularSplitting

set_option maxHeartbeats 600000 in
/-- Every label passing the intrinsic fast test has smooth local
representatives tangent to the corresponding sum of exponent spaces. -/
theorem smooth_atoms (R : RegularSplitting μ T (gen a T) U k lam E rank)
    (P : MetricPatches a O B) (ht : Ergodic T μ)
    (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    {α : ℝ} (hh : ChartHolder d T.symm α) (i : Fin k) {L : Label X}
    (hL : FastPartition μ T.toEquiv (lam i) L) :
    ∃ Y : Set X, (∀ᵐ x ∂μ, x ∈ Y) ∧ ∀ᵐ x ∂μ,
      SmoothAtom T.toEquiv Y L (lam i) (fun y => ⨆ l ∈ Finset.Iic i, tangentBand a y (E l y)) x := by
  obtain ⟨Y, b, hY, hb, hb', hsub, hcontract⟩ := hL
  obtain ⟨_, _, τ, _, hband, hlow, hhigh⟩ :=
    slower_interval (i := i) (lam := lam) (τ := lam i) fun _ h => R.strict h
  have hslow (l : Fin k) (hl : i < l) : lam l < τ := by
    linarith only [hlow, (hband l (Finset.mem_Ioi.mpr hl)).2]
  let W (x : X) := ⨆ l ∈ Finset.Iic i, tangentBand a x (E l x)
  have hs (r : ℝ) (hr : r < lam i) : ∀ᵐ x ∂μ,
      ∃ (t : ℝ) (j : V(rank (Finset.Iic i)) → X) (ρ : ℝ),
        max 0 r < t ∧ t < lam i ∧ SmoothPlaque T.toEquiv W x t j ∧
        (∃ v, t < v ∧ v < lam i ∧ CapturesAt T.toEquiv x v j) ∧ 0 < ρ ∧
        ∀ y ∈ Y, dist x y < ρ → (L.l x = L.l y ↔ ∃ s, ‖s‖ ≤ 1 ∧ j s = y) := by
    obtain ⟨t, hmin, ht'⟩ := exists_between (max_lt (max_lt hb' hhigh) hr)
    obtain ⟨hbτ, hrt⟩ := max_lt_iff.mp hmin
    obtain ⟨hbt, hτt⟩ := max_lt_iff.mp hbτ
    obtain ⟨v, htv, hv⟩ := exists_between ht'
    have hd := R.smooth_inclusive_disk P ht hf hi hh i hslow (max_lt (hb.trans hbt) hτt) htv hv
    filter_upwards [hd, hsub, hcontract v (hbt.trans htv) hv] with x hx hx' hdec
    obtain ⟨j, hj, hcover⟩ := hx
    obtain ⟨A, hA, htrack⟩ := hj.tracking
    obtain ⟨δ, hδ, hin, _⟩ := hx'
    obtain ⟨C, u, hC, hu, hout⟩ := hdec
    obtain ⟨s, hs, hnear⟩ := Metric.mem_nhds_iff.mp
      ((hcover C hC).and (weighted_near_of_decay (T := T.toEquiv) hi.continuous hbt hA hδ x))
    refine ⟨t, j, min u s, max_lt (hb.trans hbt) hrt, ht', hj, ⟨v, htv, hv, hcover⟩, lt_min hu hs, ?_⟩
    intro y hy hxy
    obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hxy
    obtain ⟨hcap, hsmall⟩ := hnear (show y ∈ ball x s by rwa [mem_ball, dist_comm])
    refine ⟨fun he => hcap (hout y hy h₁ he), ?_⟩
    rintro ⟨w, hw, rfl⟩
    refine hin _ hy ?_ (hsmall (htrack w hw))
    refine mem_iff_exp_bound.mpr ⟨t, hbt, A, hA.le, Eventually.of_forall fun n => ?_⟩
    rw [mul_comm (-t)]
    exact htrack w hw n
  refine ⟨Y, hY, ?_⟩
  have hall := ae_all_iff.mpr fun n : ℕ =>
    hs (lam i - 1 / ((n : ℝ) + 1)) (sub_lt_self _ (by positivity))
  filter_upwards [R.full, hall] with x hx h
  intro r hr
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hr)
  obtain ⟨t, j, ρ, hrt, ht', hj, hcap, hρ, he⟩ := h n
  rw [R.tangent_rank x hx (Finset.Iic i)]
  have hrt' := max_lt_iff.mp hrt
  exact ⟨t, j, ρ, max_lt hrt'.1 (by linarith only [hn, hrt'.2]), ht', hj, hcap, hρ, he⟩

/-- One invariant conull set works for all positive levels, every centre
in that set and all strict rate losses at once. -/
theorem smooth_flag (R : RegularSplitting μ T (gen a T) U k lam E rank)
    (P : MetricPatches a O B) (ht : Ergodic T μ)
    (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    {α : ℝ} (hh : ChartHolder d T.symm α) {q : ℕ} {L : ℕ → Label X} {δ : ℕ → ℝ}
    (H : UnstableFlag μ T U lam (fun x i => tangentBand a x (E i x)) q L δ) :
    ∃ Y : Set X, MeasurableSet Y ∧ (∀ᵐ x ∂μ, x ∈ Y) ∧ Y ⊆ U ∧ (∀ x, T x ∈ Y ↔ x ∈ Y) ∧
      ∀ x ∈ Y, ∀ i, 0 < lam i → SmoothAtom T.toEquiv Y (L (i.val+1)) (lam i)
        (fun y => ⨆ l ∈ Finset.Iic i, tangentBand a y (E l y)) x := by
  choose Z hZ h using fun i : {i // 0 < lam i} =>
    R.smooth_atoms P ht hf hi hh i.val (H.intrinsic i.val i.property).1
  have hall := R.full.and ((ae_all_iff.mpr hZ).and (ae_all_iff.mpr h))
  obtain ⟨D, hD, hd, hgood⟩ := exists_measurable_conull_of_ae _ hall
  have hp := ht.toMeasurePreserving
  obtain ⟨Y, hm, hY, hsub, hI⟩ := invariant_core (T := T.toEquiv)
    hp (hp.symm T) hD (ae_iff.mpr hd)
  have good := fun x hx => hgood x (hsub hx)
  exact ⟨Y, hm, hY, fun x hx => (good x hx).1, hI, fun x hx i hi' =>
    ((good x hx).2.2 ⟨i, hi'⟩).mono (fun y hy => (good y hy).2.1 ⟨i, hi'⟩)⟩

end RegularSplitting
end LedrappierYoung
