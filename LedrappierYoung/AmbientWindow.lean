import LedrappierYoung.AmbientRemainder
import LedrappierYoung.AmbientCharts
import LedrappierYoung.LinearWindow
import LedrappierYoung.WindowDecay

/-!
# Uniform contraction of sufficiently small backward orbit pairs

Normalizing a chord throughout a time window makes its coordinate sequence
a bounded approximate linear trajectory. A uniform estimate at the centre
improves the distance bound by a factor of two. Iterating this improvement
on the half line gives exponential decay.
-/

open Metric Set

namespace LedrappierYoung

variable {X V : Type} [MetricSpace X]

/-- Every pair with a uniformly close past has a common exponential bound. -/
def UniformPastContraction (T : X ≃ X) : Prop :=
  ∃ r s C : ℝ, 0 < r ∧ 0 < s ∧ 1 ≤ C ∧ ∀ x y,
    (∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] y) ≤ r) →
    ∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] y) ≤ C * scale (-s) n

variable [MeasurableSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] {T : X ≃ X} {D : X → Set X} {p : X → X → V}
    {f : X → V → V} {G : X → V →L[ℝ] V} {B M α u : ℝ}
theorem AmbientCharts.uniformPastContraction [CompactSpace X] [FiniteDimensional ℝ V]
    (P : AmbientCharts T univ D p f B)
    (F : AmbientDerivative univ f G M α)
    (hu : 0 < u) (hball : ∀ x, closedBall x u ⊆ D x)
    (hi : Continuous T.symm) (hc : Continuous fun q : X × V => G q.1 q.2)
    (h : NoBounded T G) : UniformPastContraction T := by
  have hB := zero_lt_one.trans_le P.size
  obtain ⟨N, ε, hN, he, hw⟩ := h.window hi hc (by positivity : 0 < (B * (B * 2))⁻¹)
  obtain ⟨t, ht, hrem⟩ := F.remainder he
  let r := min u (t / B)
  have hr : 0 < r := lt_min hu (div_pos ht hB)
  obtain ⟨s, C, hs, hC, htail⟩ := window_decay hN hr
  refine ⟨r, s, C, hr, hs, hC, fun x y hd => htail _ hd ?_⟩
  intro n hn R hR hlocal
  let j (i : ℤ) := ((n : ℤ) + i).toNat
  let z (i : ℤ) := T.symm^[j i] x
  let w (i : ℤ) := T.symm^[j i] y
  let v (i : ℤ) := p (z i) (w i)
  let L := B * (2 * R)
  have hL : 0 < L := by unfold L; positivity
  have hstep (i : ℤ) (hi' : |i| < (N : ℤ)) (a : X) :
      T.symm^[j (i + 1)] a = T.symm (T.symm^[j i] a) := by
    rw [show j (i + 1) = j i + 1 by have := abs_lt.mp hi'; unfold j; omega, Function.iterate_succ_apply']
  have hm (i : ℤ) : w i ∈ D (z i) :=
    hball _ (mem_closedBall.mpr (by rw [dist_comm]; exact (hd (j i)).trans (min_le_left _ _)))
  have hread (i : ℤ) : ‖v i‖ ≤ B * dist (z i) (w i) := by
    obtain ⟨hz, ho⟩ := P.origin (z i) trivial
    simpa only [ho, dist_zero_left] using P.read _ trivial _ hz _ (hm i)
  have hbound (i : ℤ) (hi' : |i| ≤ (N : ℤ)) : ‖v i‖ ≤ L :=
    (hread i).trans (mul_le_mul_of_nonneg_left
      (hlocal (j i) (by have := abs_le.mp hi'; unfold j; omega) (by have := abs_le.mp hi'; unfold j; omega)) hB.le)
  have hrec (i : ℤ) (hi' : |i| < (N : ℤ)) : ‖v (i+1) - G (z i) (v i)‖ ≤ ε * ‖v i‖ := by
    have hz : z (i+1) = T.symm (z i) := hstep i hi' x
    have hnext : w (i+1) ∈ D (T.symm (z i)) := hz ▸ hm (i+1)
    have hv : f (z i) (v i) = v (i+1) := by
      unfold v
      rw [hz]
      exact (P.step _ trivial _ (hm i) _ hnext).mpr (hstep i hi' y).symm
    obtain ⟨h₁,h₂⟩ := P.origin (z i) trivial
    obtain ⟨h₃,h₄⟩ := P.origin (T.symm (z i)) trivial
    have hzero := (P.step _ trivial _ h₁ _ h₃).mpr rfl
    rw [h₂, h₄] at hzero
    have hsmall : ‖v i‖ ≤ t :=
      (hread i).trans ((le_div_iff₀' hB).mp ((hd _).trans (min_le_right _ _)))
    simpa only [hzero, sub_zero, hv] using hrem (z i) trivial (v i) hsmall
  have hmid := hw z (fun i => L⁻¹ • v i) (fun i h' => hstep i h' x)
    (fun i h' => by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le), inv_mul_le_iff₀ hL, mul_one]
      exact hbound i h') (fun i h' => by
      rw [map_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le),
        inv_mul_le_iff₀ hL, mul_comm L ε]
      exact (hrec i h').trans (mul_le_mul_of_nonneg_left (hbound i h'.le) he.le))
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le), inv_mul_lt_iff₀ hL] at hmid
  have hwrite := P.write _ trivial _ (P.origin (z 0) trivial).1 _ (hm 0)
  rw [(P.origin (z 0) trivial).2, dist_zero_left] at hwrite
  have hfinal : dist (z 0) (w 0) ≤ R := calc
    _ ≤ B * ‖v 0‖ := hwrite
    _ ≤ B * (L * (B * (B * 2))⁻¹) := mul_le_mul_of_nonneg_left hmid.le hB.le
    _ = R := by unfold L; field_simp
  simpa only [z, w, j, add_zero, Int.toNat_natCast] using hfinal

end LedrappierYoung
