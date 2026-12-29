import LedrappierYoung.PlaqueTransport
import LedrappierYoung.WholeLeafVolume

/-!
# Increasing disks on a whole strong leaf

A fixed lower rate in the gap works for all the disks. To enlarge any
one disk we may lose a little of its extra contraction rate. A single
return captures a prescribed tail section and the whole preceding disk.
-/

noncomputable section

open Metric Filter MeasureTheory Manifold Bundle Set
open scoped Topology NNReal

namespace LedrappierYoung

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))

variable {d k m : ℕ} {X : Type} [MetricSpace X] [ChartedSpace V(d) X] [IsManifold I(d) 1 X]
    {W : ∀ x : X, Submodule ℝ (TangentSpace I(d) x)} {x : X}
    {T : X ≃ X} {t v b : ℝ} {lam : Fin k → ℝ} {i : Fin k} {K M : ℝ≥0}

/-- An exhaustion by embedded disks, with control of the backward
distances of all pairs in each closed disk. -/
def DiskExhaustion (T : X ≃ X) (lam : Fin k → ℝ) (i : Fin k)
    (W : ∀ x : X, Submodule ℝ (TangentSpace I(d) x)) (x : X) (m : ℕ) (b : ℝ) : Prop :=
  ∃ j : ℕ → V(m) → X,
    (∀ n, ∃ t, InGap lam i t ∧ b < t ∧ SmoothPlaque T W x t (j n)) ∧
    (∀ n, j n '' closedBall 0 1 ⊆ j (n+1) '' ball 0 1) ∧
    (⋃ n, j n '' ball 0 1) = strongLeaf T (lam i) x

theorem LeafGeometry.exhaust (G : LeafGeometry T lam i W x) (hb : InGap lam i b)
    (h : ∀ v, b < v → v < lam i → ∀ N : ℕ, ∃ j : V(m) → X,
      (∃ t, InGap lam i t ∧ b < t ∧ SmoothPlaque T W x t j) ∧
      Prod.mk x ⁻¹' tailSection T v N ⊆ j '' ball 0 1) :
    DiskExhaustion T lam i W x m b := by
  obtain ⟨a, hba, ha⟩ := exists_between hb.2.1
  let D := {j : V(m) → X // ∃ t, InGap lam i t ∧ b < t ∧ SmoothPlaque T W x t j}
  have grow (N : ℕ) (j : D) : ∃ f : D,
      j.val '' closedBall 0 1 ⊆ f.val '' ball 0 1 ∧
      Prod.mk x ⁻¹' tailSection T a N ⊆ f.val '' ball 0 1 := by
    obtain ⟨t, _, ht, hj⟩ := j.property
    obtain ⟨v, hv, hv'⟩ := exists_between (lt_min hba ht)
    obtain ⟨hva, hvt⟩ := lt_min_iff.mp hv'
    obtain ⟨C, hC, hc⟩ := hj.tracking
    obtain ⟨r, hr⟩ := eventually_atTop.mp (eventually_mul_scale_lt hC (neg_lt_neg hvt))
    obtain ⟨f, hf, hsub⟩ := h v hv (hva.trans ha) (max r N)
    refine ⟨⟨f, hf⟩, Subset.trans ?_ hsub, Subset.trans ?_ hsub⟩
    · rintro _ ⟨u, hu, rfl⟩ n hn
      exact (hc u (by simpa using hu) n).trans (hr n (le_of_max_le_left hn)).le
    · intro y hy n hn
      exact (hy n (le_of_max_le_right hn)).trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (neg_le_neg hva.le) (Nat.cast_nonneg _)))
  obtain ⟨f, hf, _⟩ := h a hba ha 0
  choose step hstep using grow
  let J : ℕ → D := Nat.rec ⟨f, hf⟩ step
  refine ⟨fun n => (J n).val, fun n => (J n).property,
    fun n => (hstep n (J n)).1, Subset.antisymm ?_ ?_⟩
  · refine iUnion_subset fun n => ?_
    obtain ⟨t, ht, _, hj⟩ := (J n).property
    rintro _ ⟨u, hu, rfl⟩
    exact G.mem ht hj (by simpa using (mem_ball.mp hu).le)
  · have hg : InGap lam i a := ⟨hb.1.trans hba, ha, fun l hl => (hb.2.2 l hl).trans hba⟩
    rw [← G.tail_eq hg, preimage_iUnion]
    exact iUnion_subset fun n => ((hstep n (J n)).2).trans (subset_iUnion (fun l => (J l).val '' ball 0 1) (n+1))

variable [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]

omit [BorelSpace X] [CompactSpace X] in
theorem disk_covers_tail (ht : MeasurePreserving T.symm μ μ)
    (hf : ContMDiff I(d) I(d) 1 T) (hT : LipschitzWith K T) (hi : LipschitzWith M T.symm)
    (he : ∀ᵐ z ∂μ, (W z).map (mfderiv I(d) I(d) T z).toLinearMap = W (T z))
    {ρ : X → ℝ} (hρ : Measurable ρ) (hv : 0 < v)
    (hd : ∀ᵐ z ∂μ, 0 < ρ z ∧ ∃ j : V(m) → X, SmoothPlaque T W z t j ∧
      ∀ y, (∀ n : ℕ, dist (T.symm^[n] z) (T.symm^[n] y) ≤ ρ z * scale (-v) n) →
        ∃ s, ‖s‖ < 1 ∧ j s = y) :
    ∀ᵐ x ∂μ, ∀ N : ℕ, ∃ j : V(m) → X, SmoothPlaque T W x t j ∧
      Prod.mk x ⁻¹' tailSection T v N ⊆ j '' ball 0 1 := by
  let r (k : ℕ) := 1 / ((k : ℝ) + 1)
  have hrec := ae_all_iff.mpr fun k =>
    ht.conservative.ae_mem_imp_frequently_image_mem
      (measurableSet_le (show Measurable fun _ : X => r k from measurable_const) hρ).nullMeasurableSet
  have hall := ae_all_iff.mpr fun n : ℕ => (ht.iterate n).quasiMeasurePreserving.ae (he.and hd)
  filter_upwards [hd, hrec, hall] with x hx hret hx' N
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hx.1
  have hev : ∀ᶠ p in atTop, scale (-v) p < r k := by
    have hpos : 0 < r k := by unfold r; positivity
    filter_upwards [eventually_mul_scale_lt (inv_pos.mpr hpos) (neg_lt_zero.mpr hv)] with p hp
    simpa only [scale, mul_zero, Real.exp_zero, inv_mul_lt_iff₀ hpos, mul_one] using hp
  obtain ⟨p, hp, hpr, hpN⟩ :=
    ((hret k hk.le).and_eventually (hev.and (eventually_ge_atTop N))).exists
  obtain ⟨j, hj, hcap⟩ := (hx' p).2.2
  refine ⟨_, SmoothPlaque.forward_iterate (T := T) hf hT hi (fun n => (hx' n).1) p hj, ?_⟩
  intro y hy
  have bound (n : ℕ) : dist (T.symm^[n] (T.symm^[p] x)) (T.symm^[n] (T.symm^[p] y)) ≤
      ρ (T.symm^[p] x) * scale (-v) n := by
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
    refine (hy (n + p) (by omega)).trans ?_
    have heq : scale (-v) (n + p) = scale (-v) p * scale (-v) n := by
      rw [scale, scale, scale, Nat.cast_add, add_mul, add_comm, Real.exp_add]
    rw [heq]
    exact mul_le_mul_of_nonneg_right (hpr.le.trans hp) (scale_pos _ _).le
  obtain ⟨s, hs, heq⟩ := hcap _ bound
  exact ⟨s, by simpa using hs, (congrArg (T^[p]) heq).trans (T.right_inv.iterate p y)⟩

end LedrappierYoung
