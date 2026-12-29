import LedrappierYoung.PesinFormula

/-!
# Whole atoms and open plaque neighbourhoods

For a fixed ergodic spectrum one may put both rates of an increasing
grid inside the same gap. This gives a representative of a subordinate
partition at each positive level. Only the centre is subject to any
exceptional set. Neither the other points of the atom nor the points
of the open plaque neighbourhood need be regular.
-/

open Metric Filter MeasureTheory MeasurableSpace ErgodicTheory ErgodicTheory.Entropy
open Bundle Manifold Set InvariantGraphs SmoothDynamics.Frame SmoothDynamics.FastLeaves
open SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalTower
open scoped Topology ENNReal Matrix.Norms.L2Operator

namespace LedrappierYoung

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," X ")" => (fun x : X => TangentSpace I(d) x)

section
variable {d k : ℕ} {X : Type} [MetricSpace X] [MeasurableSpace X]
    [ChartedSpace V(d) X] [IsManifold I(d) 1 X]
    {μ : Measure X} {T : X ≃ X} {lam : Fin k → ℝ} {i : Fin k}
    {W : ∀ x : X, Submodule ℝ (TangentSpace I(d) x)} {Q : Label X}

/-- The atom is contained in the entire strong leaf and contains the
image of an open neighbourhood of zero in a full-rank plaque. -/
def PlaqueSubordinate (μ : Measure X) (T : X ≃ X) (lam : Fin k → ℝ) (i : Fin k)
    (W : ∀ x : X, Submodule ℝ (TangentSpace I(d) x)) (Q : Label X) : Prop :=
  ∀ᵐ x ∂μ, (∀ y, Q.l x = Q.l y → y ∈ strongLeaf T (lam i) x) ∧
    ∃ t, InGap lam i t ∧ ∃ j : V(Module.finrank ℝ (W x)) → X,
      SmoothPlaque T W x t j ∧ ∀ᶠ u in 𝓝 0, Q.l x = Q.l (j u)

theorem PlaqueSubordinate.strong (h : PlaqueSubordinate μ T lam i W Q) :
    StronglySubordinate μ T lam i W Q := by
  obtain ⟨Y, hY, hs⟩ := conull_points (μ := μ) h
  refine ⟨Y, hY, fun x hx => ?_⟩
  obtain ⟨ha, t, ht, j, hj, he⟩ := hs x hx
  exact ⟨fun y _ => ha y, t, ht, j, hj, he.mono fun _ hu _ => hu⟩

theorem PlaqueSubordinate.all_charts (h : PlaqueSubordinate μ T lam i W Q)
    (hg : ∀ᵐ x ∂μ, LeafGeometry T lam i W x) :
    ∀ᵐ x ∂μ, ∀ t, InGap lam i t → ∀ j : V(Module.finrank ℝ (W x)) → X,
      SmoothPlaque T W x t j → ∀ᶠ u in 𝓝 0, Q.l x = Q.l (j u) := by
  filter_upwards [h, hg] with x hx gx t ht j hj
  obtain ⟨s, hs, f, hf, he⟩ := hx.2
  exact gx.eventually hs hf ht hj (p := fun y => Q.l x = Q.l y) he

end

section
variable {d m : ℕ} {X : Type} [MetricSpace X] [ChartedSpace V(d) X] [IsManifold I(d) 1 X]
    {T : X ≃ X} {W : ∀ x : X, Submodule ℝ (TangentSpace I(d) x)}
    {t c ε : ℝ} {x : X} {j : V(m) → X}

/-- Shrinking the parameter ball makes the prefactor arbitrarily small. -/
theorem SmoothPlaque.small_tube (hj : SmoothPlaque T W x t j) (hc : c < t) (hε : 0 < ε) :
    ∀ᶠ u in 𝓝 (0 : V(m)), ∀ n : ℕ,
      dist (T.symm^[n] x) (T.symm^[n] (j u)) ≤ ε * scale (-c) n := by
  obtain ⟨B, _, hB, _, hb⟩ := hj.bounds
  filter_upwards [ball_mem_nhds (0 : V(m)) (lt_min zero_lt_one (div_pos hε hB))] with u hu n
  have hu' : ‖u‖ < min 1 (ε / B) := by simpa using mem_ball.mp hu
  obtain ⟨hu₁, hu₂⟩ := lt_min_iff.mp hu'
  have h := (hb 0 (by simp) u hu₁.le).2 n
  rw [hj.centre, dist_zero_left, mul_right_comm] at h
  have he : B * ‖u‖ ≤ ε := by
    rw [mul_comm]
    exact ((lt_div_iff₀ hB).mp hu₂).le
  have hn : scale (-t) n ≤ scale (-c) n :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (neg_le_neg hc.le) (Nat.cast_nonneg _))
  exact h.trans (mul_le_mul he hn (scale_pos _ _).le hε.le)

end

section
variable {d k q : ℕ} {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [ChartedSpace V(d) X] [IsManifold I(d) 1 X] [RiemannianBundle TX(d,X)]
    [IsContinuousRiemannianBundle V(d) TX(d,X)] [IsRiemannianManifold I(d) X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X}
    {U : Set X} {lam : Fin k → ℝ} {W : ∀ x : X, Fin k → Submodule ℝ (TangentSpace I(d) x)}
    {L : ℕ → Label X} {δ : ℕ → ℝ} {i : Fin k} {x : X}

local notation "F(" i ")" => (fun y => ⨆ l ∈ Finset.Iic i, W y l)

variable (H : VolumeFlag μ T U lam W q L δ)
include H

/-- Two arbitrarily close thresholds avoid any pinching hypothesis.
The partition can be chosen independently for each positive level. -/
theorem VolumeFlag.exists_plaqueSubordinate
    (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    {α : ℝ} (hh : ChartHolder d T α) (hpos : 0 < lam i) :
    ∃ Q : Label X, Q.alg ≤ MeasurableSpace.comap T Q.alg ∧
      PlaqueSubordinate μ T.toEquiv lam i F(i) Q := by
  obtain ⟨a, O, B, P⟩ := choose_metric_patches (d := d) (X := X)
  obtain ⟨_, _, _, _, _, _, A, _, hu, hball⟩ :=
    Atlas.manifold_atlas P (T := T) hi (hh.inverse hf hi)
  obtain ⟨_, _, _, _, hπ, hj⟩ := A.embedding hu hball
  obtain ⟨c, hc⟩ := exists_inGap H.spectrum.decreasing hpos
  obtain ⟨b, hb, hbc⟩ := hc.lower
  obtain ⟨Q, hinc, hg⟩ := increasing_grid_between (μ := μ) T hπ hj hb.1 hbc
  refine ⟨Q, hinc, ?_⟩
  obtain ⟨Y, _, hY, _, _, hreg⟩ := H.regular
  filter_upwards [hY, hg] with y hy hgrid
  obtain ⟨geom, atom, _⟩ := hreg i hpos y hy
  obtain ⟨hsub, ε, hε, hcut⟩ := hgrid
  obtain ⟨t, j, _, ht, htχ, hp, _⟩ := atom c hc.2.1
  obtain ⟨ht₀, hct⟩ := max_lt_iff.mp ht
  rw [geom.gap b hb] at hsub
  exact ⟨hsub, t, ⟨ht₀, htχ, fun l hl => (hc.2.2 l hl).trans hct⟩, j, hp,
    (hp.small_tube hct hε).mono fun u hu' => hcut (j u) hu'⟩

/-- Universal quantification over the full-neighbourhood representatives
is nonvacuous at the last positive exponent. -/
theorem VolumeFlag.pesin_iff_all_plaqueSubordinate
    (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    {α : ℝ} (hh : ChartHolder d T α) (hlast : i.val+1 = q) (hx : x ∈ U) :
    ksEntropy μ T = ((∑ j : Fin k with 0 < lam j,
      lam j * Module.finrank ℝ (W x j) : ℝ) : EReal) ↔
      ∀ Q : Label X, PlaqueSubordinate μ T.toEquiv lam i F(i) Q →
        ∀ᵐ y ∂μ, ∀ t, InGap lam i t → ∀ j : V(Module.finrank ℝ (F(i) x)) → X,
          SmoothPlaque T.toEquiv F(i) y t j → PlaqueAC (Q.law μ y) j := by
  constructor
  · intro he Q hQ
    exact (H.pesin_iff_plaque_ac hlast hx hQ.strong).mp he
  · intro ha
    obtain ⟨Q, _, hQ⟩ := H.exists_plaqueSubordinate hf hi hh
      ((H.flag.positive i).mpr (by omega))
    exact (H.pesin_iff_plaque_ac hlast hx hQ.strong).mpr (ha Q hQ)

end
end LedrappierYoung
