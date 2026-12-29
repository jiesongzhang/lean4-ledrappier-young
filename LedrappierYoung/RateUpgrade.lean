import LedrappierYoung.Slack
import SmoothDynamics.FastLeaves
import Mathlib.Dynamics.Ergodic.Conservative

/-!
# From local tracking to a rate on an entire fast leaf

A single return time suffices for each pair. The centre returns to a
block with a fixed working radius after the two backward orbits have
become close and the whole remaining tail fits in the slow tube.
The returned estimate then controls the tail at the faster rate.
-/

open Filter Metric MeasureTheory Set SmoothDynamics.FastLeaves
open scoped Topology

namespace LedrappierYoung

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {μ : Measure X} {T : X ≃ X} {v a b : ℝ}

private def rateBlock (T : X ≃ X) (v a ρ C : ℝ) : Set X :=
  {x | ∀ y, dist x y ≤ ρ →
    (∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] y) ≤ scale (-v) n) →
    ∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] y) ≤ C * scale (-a) n}

/-- A violation is witnessed at one time with a positive rational
margin. Keeping the initial radius closed makes each projection compact. -/
private theorem measurableSet_rateBlock (hi : Continuous T.symm) (v a ρ C : ℝ) :
    MeasurableSet (rateBlock T v a ρ C) := by
  let d (n : ℕ) (p : X × X) := dist (T.symm^[n] p.1) (T.symm^[n] p.2)
  have hd (n : ℕ) : Continuous (d n) :=
    ((hi.iterate n).comp continuous_fst).dist ((hi.iterate n).comp continuous_snd)
  let A : Set (X × X) := {p | dist p.1 p.2 ≤ ρ} ∩ {p | ∀ n : ℕ, d n p ≤ scale (-v) n}
  have hA : IsClosed A := by
    refine (isClosed_le (continuous_fst.dist continuous_snd) continuous_const).inter ?_
    simp only [ofPred_forall]
    exact isClosed_iInter fun n => isClosed_le (hd n) continuous_const
  let F (n k : ℕ) := A ∩ {p | C * scale (-a) n + 1 / ((k : ℝ) + 1) ≤ d n p}
  have hF (n k : ℕ) : IsClosed (Prod.fst '' F n k) := by
    have h : IsClosed (F n k) := hA.inter (isClosed_le continuous_const (hd n))
    exact (h.isCompact.image continuous_fst).isClosed
  have he : (rateBlock T v a ρ C)ᶜ = ⋃ n, ⋃ k, Prod.fst '' F n k := by
    ext x
    constructor
    · intro hx
      by_contra h
      apply hx
      intro y hy hslow n
      by_contra! hbad
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hbad)
      refine h (mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨k, (x, y), ⟨⟨hy, hslow⟩, ?_⟩, rfl⟩⟩)
      change C * scale (-a) n + 1 / ((k : ℝ) + 1) ≤ dist (T.symm^[n] x) (T.symm^[n] y)
      linarith only [hk]
    · intro hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      obtain ⟨k, p, hp, rfl⟩ := mem_iUnion.mp hn
      intro h
      have hle : d n p ≤ C * scale (-a) n := h p.2 hp.1.1 hp.1.2 n
      exact (not_lt_of_ge hle) ((lt_add_of_pos_right _ (by positivity :
        0 < 1 / ((k : ℝ) + 1))).trans_le hp.2)
  have hm : MeasurableSet (rateBlock T v a ρ C)ᶜ := by
    rw [he]
    exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun k => (hF n k).measurableSet
  simpa only [compl_compl] using hm.compl

variable [IsProbabilityMeasure μ]

/-- The exceptional set is independent of the second point, which need
not be regular or even in the support of the invariant measure. -/
theorem upgrade_rate (ht : MeasurePreserving T.symm μ μ) (hi : Continuous T.symm)
    (hv : 0 < v)
    (hlocal : ∀ᵐ x ∂μ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x,
      (∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] y) ≤ scale (-v) n) →
      ∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] y) ≤ C * scale (-a) n) :
    ∀ᵐ x ∂μ, ∀ y ∈ leaf T v x, ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      dist (T.symm^[n] x) (T.symm^[n] y) ≤ C * scale (-a) n := by
  let r (k : ℕ) := 1 / ((k : ℝ) + 1)
  have hr (k : ℕ) : 0 < r k := by unfold r; positivity
  have hrec := ae_all_iff.mpr fun k : ℕ => ae_all_iff.mpr fun m : ℕ =>
    ht.conservative.ae_mem_imp_frequently_image_mem
      (measurableSet_rateBlock hi v a (r k) m).nullMeasurableSet
  filter_upwards [hlocal, hrec] with x hx hxrec
  obtain ⟨C, hC, hloc⟩ := hx
  obtain ⟨u, hu, hgood⟩ := Metric.mem_nhds_iff.mp hloc
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hu
  obtain ⟨m, hm⟩ := exists_nat_gt C
  have hblock : x ∈ rateBlock T v a (r k) m := by
    intro z hz hslow n
    have hzu : z ∈ ball x u := by rw [mem_ball, dist_comm]; exact hz.trans_lt hk
    exact (hgood hzu hslow n).trans (mul_le_mul_of_nonneg_right hm.le (scale_pos _ _).le)
  intro y hy
  have htail : ∀ᶠ n : ℕ in atTop, dist (T.symm^[n] x) (T.symm^[n] y) < scale (-v) n := by
    apply eventually_dist_lt hy (R := scale (-v)) zero_lt_one
    exact Eventually.of_forall fun n => by
      rw [one_mul]
      exact (congrArg Real.exp (mul_comm (-v) (n : ℝ))).le
  obtain ⟨N, hN⟩ := eventually_atTop.mp htail
  have hnear := (dist_tendsto_zero hy hv.le).eventually_lt_const (hr k)
  obtain ⟨j, hj, hjd, hjN⟩ :=
    ((hxrec k m hblock).and_eventually (hnear.and (eventually_ge_atTop N))).exists
  have hinput (n : ℕ) :
      dist (T.symm^[n] (T.symm^[j] x)) (T.symm^[n] (T.symm^[j] y)) ≤ scale (-v) n := by
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
    refine (hN (n + j) (by omega)).le.trans (Real.exp_le_exp.mpr ?_)
    exact mul_le_mul_of_nonpos_right (Nat.cast_le.mpr (by omega : n ≤ n + j)) (neg_nonpos.mpr hv.le)
  have hout := hj (T.symm^[j] y) hjd.le hinput
  refine ⟨(m : ℝ) * scale a j, mul_pos (hC.trans hm) (scale_pos _ _), ?_⟩
  filter_upwards [eventually_ge_atTop j] with n hn
  have h := hout (n - j)
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.sub_add_cancel hn] at h
  apply h.trans_eq
  unfold scale
  rw [Nat.cast_sub hn, mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- The local improvement gives an inclusion of the entire strict
fast leaf at every cutoff below the output rate. -/
theorem upgrade_leaf (ht : MeasurePreserving T.symm μ μ) (hi : Continuous T.symm)
    (hv : 0 < v)
    (hlocal : ∀ᵐ x ∂μ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x,
      (∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] y) ≤ scale (-v) n) →
      ∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] y) ≤ C * scale (-a) n)
    (hb : b < a) : ∀ᵐ x ∂μ, leaf T v x ⊆ leaf T b x := by
  filter_upwards [upgrade_rate ht hi hv hlocal] with x hx
  intro y hy
  obtain ⟨C, hC, htail⟩ := hx y hy
  refine mem_iff_exp_bound.mpr ⟨a, hb, C, hC.le, htail.mono fun n hn => ?_⟩
  rw [mul_comm (-a)]
  exact hn

end LedrappierYoung
