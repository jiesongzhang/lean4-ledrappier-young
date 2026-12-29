import LedrappierYoung.LeafSectionsVolume
import SmoothDynamics.ConditionalCylinder

/-!
# Pulling tracking tubes back to the initial time

Two pieces with different return times must be disjoint if their
centres have different labels at the earlier time. No label condition
is imposed on the points inside the tubes.
-/

noncomputable section

open MeasureTheory Filter Set Metric InvariantGraphs SmoothDynamics.ConditionalCylinder
open scoped Topology ENNReal

namespace LedrappierYoung

variable {X : Type} [MetricSpace X] {T : X ≃ X} {n m : ℕ} {x y z : X} {v δ : ℝ}

/-- Initial points whose images at time n stay in the indicated
backward tube for the entire past, including times before zero. -/
def pullTube (T : X ≃ X) (v δ : ℝ) (n : ℕ) (y : X) : Set X :=
  {z | ∀ j : ℕ, dist (T.symm^[j] (T^[n] y)) (T.symm^[j] (T^[n] z)) ≤ δ * scale (-v) j}

theorem isClosed_pullTube (hf : Continuous T) (hi : Continuous T.symm) (v δ : ℝ) (n : ℕ) :
    IsClosed {p : X × X | p.2 ∈ pullTube T v δ n p.1} := by
  change IsClosed {p : X × X | ∀ j : ℕ, dist (T.symm^[j] (T^[n] p.1)) (T.symm^[j] (T^[n] p.2)) ≤ δ * scale (-v) j}
  simp only [ofPred_forall]
  exact isClosed_iInter fun j => isClosed_le
    ((((hi.iterate j).comp (hf.iterate n)).comp continuous_fst).dist
      (((hi.iterate j).comp (hf.iterate n)).comp continuous_snd)) continuous_const

theorem pullTube_bound (h : z ∈ pullTube T v δ m y) (hn : n ≤ m) (j : ℕ) :
    dist (T.symm^[j] (T^[n] y)) (T.symm^[j] (T^[n] z)) ≤
      δ * scale (-v) (m-n) * scale (-v) j := by
  have he (w : X) : T.symm^[j + (m-n)] (T^[m] w) = T.symm^[j] (T^[n] w) := by
    rw [Function.iterate_add_apply, show T^[m] w = T^[m-n] (T^[n] w) by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hn]]
    exact congrArg (T.symm^[j]) (T.left_inv.iterate (m - n) (T^[n] w))
  have hb := h (j + (m-n))
  rw [he, he, scale, Nat.cast_add, add_mul, add_comm, Real.exp_add, ← mul_assoc] at hb
  exact hb

theorem pullTube_mono (hv : 0 < v) (hd : 0 < δ) (hn : n ≤ m) :
    pullTube T v δ m y ⊆ pullTube T v δ n y := by
  intro z hz j
  refine (pullTube_bound hz hn j).trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hd.le ?_) (scale_pos _ _).le)
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
    (neg_nonpos.mpr hv.le))

theorem pullTube_shrink (hv : 0 < v) (hd : 0 < δ) {O : Set X} (ho : IsOpen O) (hy : y ∈ O) :
    ∀ᶠ n : ℕ in atTop, pullTube T v δ n y ⊆ O := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ho y hy
  filter_upwards [eventually_mul_scale_lt (div_pos hd hr) (neg_lt_zero.mpr hv)] with n hn z hz
  have h := pullTube_bound hz (Nat.zero_le n) 0
  simp only [Function.iterate_zero_apply, Nat.sub_zero, scale, Nat.cast_zero, zero_mul,
    Real.exp_zero, mul_one] at h
  apply hball
  rw [mem_ball, dist_comm]
  rw [div_mul_eq_mul_div, scale, scale, mul_zero, Real.exp_zero, div_lt_one hr] at hn
  exact h.trans_lt hn

theorem pullTube_tail {w : ℝ} (hw : w < v) (hv : 0 < v) (hd : 0 < δ) :
    ∃ N : ℕ, ∀ r : ℕ, ∀ y ∈ Prod.mk x ⁻¹' tailSection T v r, ∀ n : ℕ,
      pullTube T v δ n y ⊆ Prod.mk x ⁻¹' tailSection T w (max N r) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (eventually_mul_scale_lt (add_pos zero_lt_one hd) (neg_lt_neg hw))
  refine ⟨N, fun r y hy n z hz j hj => ?_⟩
  have h := pullTube_mono hv hd (Nat.zero_le n) hz j
  specialize hN j (le_of_max_le_left hj)
  rw [add_mul, one_mul] at hN
  exact (dist_triangle _ (T.symm^[j] y) _).trans
    ((add_le_add (hy j (le_of_max_le_right hj)) h).trans hN.le)

variable [MeasurableSpace X] {L : Label X} {B Y : Set X}

theorem pullTube_disjoint (hv : 0 < v) (hd : 0 < δ)
    (hb : ∀ x ∈ B, ∀ y ∈ Y, (∀ j : ℕ,
      dist (T.symm^[j] x) (T.symm^[j] y) ≤ δ * scale (-v) j) → L.l x = L.l y)
    (hx : T^[n] x ∈ B) (hy : T^[n] y ∈ Y) (hn : n ≤ m)
    (hne : y ∉ atom T L.l x n) :
    Disjoint (pullTube T v (δ/2) n x) (pullTube T v (δ/2) m y) := by
  refine disjoint_left.mpr fun z h₁ h₂ => hne (hb _ hx _ hy fun j => ?_).symm
  have h := pullTube_mono hv (half_pos hd) hn h₂ j
  refine (dist_triangle _ (T.symm^[j] (T^[n] z)) _).trans ?_
  rw [dist_comm (T.symm^[j] (T^[n] z))]
  exact (add_le_add (h₁ j) h).trans (by rw [← add_mul, add_halves])

end LedrappierYoung
