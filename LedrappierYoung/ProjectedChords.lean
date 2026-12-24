import LedrappierYoung.FastGraph
import LedrappierYoung.Bands

/-!
# Backward distances on the constructed transversal

Two solutions of the boundary problem belong to the original coarse
leaf. Read both in one family of moving charts. Their initial horizontal
difference is zero, so the middle component controls their initial
separation, even if the slow coordinates are nonzero.
-/

open MeasureTheory Metric Set SmoothDynamics.FastLeaves

namespace LedrappierYoung.MovingChart

variable {X S W U : Type} [MetricSpace X]
    [NormedAddCommGroup S] [NormedAddCommGroup W] [NormedAddCommGroup U]
    [NormedSpace ℝ W] [NormedSpace ℝ U]
    [MeasurableSpace X] [MeasurableSpace S] [MeasurableSpace W] [MeasurableSpace U]
    {G : MovingChart X S W U} {T : X ≃ X} {A : Set X} {coarse : X → X → Prop}
    {τ a b f g η M r κ R : ℝ} {C : X → ℝ} {x y : X}

local notation "E" => S × W × U

namespace Atlas

variable (H : G.Atlas T A coarse g η M C) (D : G.Estimates A τ a b g η r κ R)
include H D

/-- The centre x can differ from both endpoints of the chord. -/
theorem chord (hx : x ∈ A) {u v : X} (hu : G.Inside T x u) (hv : G.Inside T x v)
    (hl : v ∈ leaf T τ u) :
    (∀ n : ℕ, dist (T.symm^[n] u) (T.symm^[n] v) ≤
      C x * scale (-a) n * dist (G.read x 0 u) (G.read x 0 v)) ∧
    ((G.read x 0 u).1 = (G.read x 0 v).1 →
      dist (G.read x 0 u) (G.read x 0 v) =
        dist (G.read x 0 u).2.1 (G.read x 0 v).2.1 ∧
      ∀ n : ℕ, dist (G.read x 0 u).2.1 (G.read x 0 v).2.1 ≤
        C x * scale b n * dist (T.symm^[n] u) (T.symm^[n] v)) := by
  refine split_distances (z := G.path T x u) (w := G.path T x v)
    D.slow_gap D.middle_gap (D.fast_gap.trans D.weight.fast) D.loss rfl
    (H.size.trans (H.distortion x)) (D.step x hx)
    (fun n => H.image x hx n (hu n)) (fun n => H.image x hx n (hv n))
    (H.mapped hx hu) (H.mapped hx hv)
    (fun n => H.read_bound x hx n _ (hu n) _ (hv n)) ?_ hl
  exact fun n => (H.inverse_bound x hx n _ (hu n) _ (hv n)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (H.distortion x)
      (scale_pos _ _).le) dist_nonneg)

/-- The factor 2 comes from normalizing the chart to the unit ball. -/
theorem projected (hx : x ∈ A) (hy : y ∈ A) (h : coarse x y)
    (hl : y ∈ leaf T τ x) (ht : τ < f) (hg : f + η ≤ g)
    {u v : X} (hu : G.Stays T g x u) (hv : G.Stays T g y v)
    (h₁ : (G.read x 0 u).1 = 0) (h₂ : (G.read y 0 v).1 = 0) :
    SectionControl T x y u v
      (dist ((1/2 : ℝ) • (G.read x 0 u).2.1) ((1/2 : ℝ) • (G.read y 0 v).2.1))
      a b f (2 * C x) := by
  have hl' := mem_trans (mem_symm (H.fast hx hu hg ht)) (mem_trans hl (H.fast hy hv hg ht))
  obtain ⟨hup, hlow⟩ := H.chord D hx hu.1 (H.include_stay hx hy h hv) hl'
  rw [← H.shared x hx y hy h] at h₂ ⊢
  obtain ⟨he, hh⟩ := hlow (h₁.trans h₂.symm)
  have hcx := H.size.trans (H.distortion x)
  have hc : M ≤ 2 * C x := by linarith only [H.distortion x, hcx]
  rw [dist_smul₀, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  refine ⟨mul_nonneg (by norm_num) dist_nonneg, fun n => ?_, fun n => ?_, fun n => ?_, fun n => ?_⟩
  · exact (H.fast_bound hx hu hg n).trans (mul_le_mul_of_nonneg_right hc (scale_pos _ _).le)
  · exact (H.fast_bound hy hv hg n).trans (mul_le_mul_of_nonneg_right hc (scale_pos _ _).le)
  · refine (hup n).trans_eq ?_
    rw [he]
    ring
  · refine (mul_le_of_le_one_left dist_nonneg (by norm_num : (1/2 : ℝ) ≤ 1)).trans
      ((hh n).trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hcx])
      (scale_pos _ _).le) dist_nonneg

variable [NormedSpace ℝ S] [CompleteSpace S] [CompleteSpace W] [CompleteSpace U]
    [BorelSpace S] [BorelSpace W] [BorelSpace U] [SecondCountableTopology S]
    [SecondCountableTopology W] [SecondCountableTopology U]

/-- All three backward inequalities, with the transversal and prefactor
constructed from the charts. -/
theorem coordinate (ht : τ < f) (hg : f + η ≤ g)
    (hleaf : ∀ x ∈ A, ∀ y ∈ A, coarse x y → y ∈ leaf T τ x) :
    ∃ (π : X → W) (B : X → ℝ), Measurable π ∧ (∀ x, ‖π x‖ ≤ 1) ∧
      Measurable B ∧ (∀ x, 1 ≤ B x) ∧
      ∀ x ∈ A, ∀ y ∈ A, coarse x y → BackwardControl T x y (dist (π x) (π y)) a b f (B x) := by
  obtain ⟨π, hm, hb, hit⟩ := H.section_coordinate D
  have hc (x) := H.size.trans (H.distortion x)
  have hC := H.distortion_meas
  refine ⟨π, fun x => 4 * (2 * C x)^2, hm, hb, by fun_prop, fun x => by nlinarith [hc x], ?_⟩
  intro x hx y hy h
  obtain ⟨u, ⟨hu, hu₁, hu₂⟩, _⟩ := hit x hx
  obtain ⟨v, ⟨hv, hv₁, hv₂⟩, _⟩ := hit y hy
  have hl := hleaf _ hx _ hy h
  have hs := H.projected D hx hy h hl ht hg hu hv hu₁ hv₁
  rw [← hu₂, ← hv₂] at hs
  have hb' := hs.bounds (by linarith [hc x])
  refine ⟨fun n => ?_, fun n => (hb' n).1, fun n => (hb' n).2⟩
  have hy' := H.include_stay hx hy h (H.self hy)
  have h₀ : dist (G.read x 0 x) (G.read x 0 y) ≤ C x * dist x y := by
    simpa [scale] using H.read_bound x hx 0 x (H.native x hx 0) y (hy' 0)
  have ho := (H.chord D hx (H.native x hx) hy' hl).1 n
  have hx' := zero_le_one.trans (hc x)
  refine (ho.trans (mul_le_mul_of_nonneg_left h₀ (mul_nonneg hx' (scale_pos _ _).le))).trans ?_
  have h₁ : C x ^ 2 ≤ 4 * (2*C x)^2 := by nlinarith [sq_nonneg (C x)]
  calc
    _ = (C x)^2 * (scale (-a) n * dist x y) := by ring
    _ ≤ _ := mul_le_mul h₁ (le_add_of_nonneg_right (scale_pos _ _).le)
      (mul_nonneg (scale_pos _ _).le dist_nonneg) (by positivity)

end Atlas
end LedrappierYoung.MovingChart
