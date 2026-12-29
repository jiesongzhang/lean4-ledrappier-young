import LedrappierYoung.PlaqueGerm
import LedrappierYoung.SmoothAtom
import LedrappierYoung.RateUpgrade

/-!
# No intermediate rates inside a positive spectral gap

At a regular centre a slow plaque contains the germ of a faster one.
They have the same dimension and tangent image. A common projection
therefore gives the converse inclusion. Recurrence for an ambient
distance estimate then upgrades all pairs in the slow leaf at once.
-/

noncomputable section

open Metric Filter MeasureTheory ErgodicTheory Manifold Bundle Set SmoothDynamics.Frame
open InvariantGraphs SmoothDynamics.FastLeaves
open scoped Topology Matrix.Norms.L2Operator

namespace LedrappierYoung

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," X ")" => (fun x : X => TangentSpace I(d) x)

/-- All positive tests strictly below the specified exponent, so a
point with exactly that contraction exponent is included. -/
def strongLeaf {X : Type} [MetricSpace X] (T : X ≃ X) (χ : ℝ) (x : X) : Set X :=
  {y | ∀ a : ℝ, 0 < a → a < χ → y ∈ leaf T a x}

/-- A cutoff strictly below the selected positive level and strictly
above all subsequent levels, including any neutral level. -/
def InGap {k : ℕ} (lam : Fin k → ℝ) (i : Fin k) (v : ℝ) : Prop :=
  0 < v ∧ v < lam i ∧ ∀ j > i, lam j < v

section
variable {X : Type} [MetricSpace X] {d m : ℕ} [ChartedSpace V(d) X] [IsManifold I(d) 1 X]
    {T : X ≃ X} {W : ∀ x : X, Submodule ℝ (TangentSpace I(d) x)}
    {x : X} {t s v : ℝ} {j k : V(m) → X}

theorem SmoothPlaque.faster_germ {m' : ℕ} {k : V(m') → X} (_hj : SmoothPlaque T W x t j) (hc : CapturesAt T x v j)
    (hk : SmoothPlaque T W x s k) (hvs : v < s) :
    ∀ᶠ u in 𝓝 (0 : V(m')), ∃ w, ‖w‖ ≤ 1 ∧ j w = k u := by
  obtain ⟨C, hC, htrack⟩ := hk.tracking
  have h0 : (0 : V(m')) ∈ ball (0 : V(m')) 1 := mem_ball_self zero_lt_one
  have hcont : ContinuousAt k 0 :=
    hk.regular.continuousOn.continuousAt (isOpen_ball.mem_nhds h0)
  have hnear : Tendsto k (𝓝 0) (𝓝 x) := by rw [← hk.centre]; exact hcont
  filter_upwards [hnear.eventually (hc C hC), ball_mem_nhds (0 : V(m')) zero_lt_one]
    with u hu hu'
  apply hu
  intro n
  refine (htrack u (by simpa using (mem_ball.mp hu').le) n).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (neg_le_neg hvs.le) (Nat.cast_nonneg _))) hC.le

/-- A faster disk supplies a uniform improvement for nearby pairs in
the slower tube. The output only involves the ambient metric. -/
theorem SmoothPlaque.improve (hj : SmoothPlaque T W x t j) (hc : CapturesAt T x v j)
    (hk : SmoothPlaque T W x s k) (hvs : v < s) (hr : Module.finrank ℝ (W x) = m) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x,
      (∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] y) ≤ scale (-v) n) →
        ∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] y) ≤ C * scale (-s) n := by
  obtain ⟨ρ, hρ, hsub⟩ := Metric.mem_nhds_iff.mp
    (hj.reverse_germ hk hr (hj.faster_germ hc hk hvs))
  obtain ⟨_, D, _, hD, hbound⟩ := hj.bounds
  obtain ⟨C, hC, htrack⟩ := hk.tracking
  refine ⟨C, hC, ?_⟩
  filter_upwards [hc 1 zero_lt_one, ball_mem_nhds x (div_pos hρ hD)] with y hy hy' h
  obtain ⟨u, hu, rfl⟩ := hy (fun n => by rw [one_mul]; exact h n)
  have hd := (hbound u hu 0 (by simp)).1
  rw [hj.centre] at hd
  have hu' : u ∈ ball (0 : V(m)) ρ := mem_ball.mpr
    (hd.trans_lt ((lt_div_iff₀' hD).mp (mem_ball.mp hy')))
  obtain ⟨w, hw, he⟩ := hsub hu'
  rw [← he]
  exact htrack w hw

end

variable {d k : ℕ} {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [ChartedSpace V(d) X] [IsManifold I(d) 1 X] [RiemannianBundle TX(d,X)]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X}
    {a : Choice d X} {O : X → Set X} {B : ℝ} {U : Set X} {lam : Fin k → ℝ}
    {E : Fin k → X → Submodule ℝ V(d)} {rank : Finset (Fin k) → ℕ}

namespace RegularSplitting

variable (R : RegularSplitting μ T (gen a T) U k lam E rank)
    (P : MetricPatches a O B) (ht : Ergodic T μ)
    (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    {α : ℝ} (hh : ChartHolder d T.symm α)

include R P ht hf hi hh

theorem leaf_upgrade (i : Fin k) {v b : ℝ} (hv : InGap lam i v) (hb : b < lam i) :
    ∀ᵐ x ∂μ, leaf T.toEquiv v x ⊆ leaf T.toEquiv b x := by
  obtain ⟨_, _, τ, _, hband, hlow, hhigh⟩ := slower_interval (i := i) (lam := lam) (τ := v) hv.2.2
  have hslow (l : Fin k) (hl : i < l) : lam l < τ := by
    linarith only [hlow, (hband l (Finset.mem_Ioi.mpr hl)).2]
  obtain ⟨t, ht₁, htv⟩ := exists_between (max_lt hv.1 hhigh)
  obtain ⟨s, hs, hs'⟩ := exists_between (max_lt hv.2.1 hb)
  obtain ⟨hvs, hbs⟩ := max_lt_iff.mp hs
  obtain ⟨w, hw, hw'⟩ := exists_between hs'
  have h₁ := R.smooth_inclusive_disk P ht hf hi hh i hslow ht₁ htv hv.2.1
  have h₂ := R.smooth_inclusive_disk P ht hf hi hh i hslow
    (ht₁.trans (htv.trans hvs)) hw hw'
  refine upgrade_leaf (T := T.toEquiv) (ht.toMeasurePreserving.symm T) hi.continuous hv.1 ?_ hbs
  filter_upwards [R.full, h₁, h₂] with x hx hx₁ hx₂
  obtain ⟨j, hj, hcap⟩ := hx₁
  obtain ⟨k', hk, _⟩ := hx₂
  exact hj.improve hcap hk hvs (R.tangent_rank x hx (Finset.Iic i))

/-- The conull set is independent of both the cutoff and the second
point. The latter need not be a regular point or belong to the support. -/
theorem gap_leaf (i : Fin k) :
    ∀ᵐ x ∂μ, ∀ v : ℝ, InGap lam i v →
      leaf T.toEquiv v x = strongLeaf T.toEquiv (lam i) x := by
  have hall := ae_all_iff.mpr fun v : {v : ℚ // InGap lam i v} =>
    ae_all_iff.mpr fun b : {b : ℚ // (b : ℝ) < lam i} =>
      R.leaf_upgrade P ht hf hi hh i v.property b.property
  filter_upwards [hall] with x hx v hv
  refine Subset.antisymm ?_ (fun _ hy => hy v hv.1 hv.2.1)
  intro y hy b _ hb
  obtain ⟨a', ha, C, hC, hbound⟩ := mem_iff_exp_bound.mp hy
  obtain ⟨r, hvr, hr⟩ := exists_rat_btwn (lt_min ha hv.2.1)
  obtain ⟨s, hbs, hs⟩ := exists_rat_btwn hb
  have hrg : InGap lam i r :=
    ⟨hv.1.trans hvr, (lt_min_iff.mp hr).2, fun j hj => (hv.2.2 j hj).trans hvr⟩
  have hym : y ∈ leaf T.toEquiv r x :=
    mem_iff_exp_bound.mpr ⟨a', (lt_min_iff.mp hr).1, C, hC, hbound⟩
  exact leaf_antitone hbs.le (hx ⟨r, hrg⟩ ⟨s, hs⟩ hym)

end RegularSplitting
end LedrappierYoung
