import LedrappierYoung.MetricTracking
import LedrappierYoung.WindowBound
import LedrappierYoung.TemperedRadius

/-!
# Tracking on the interior of a fast disk

At a fixed centre the tail of the tracking condition is automatic
for an entire family with a common exponential bound. Continuity only
enters at finitely many times. The argument works for a second radius
chosen independently of the disk.
-/

open Filter Metric SmoothDynamics.FastLeaves
open scoped Topology

namespace LedrappierYoung

variable {X S : Type} [MetricSpace X] [NormedAddCommGroup S]
    {T : X ≃ X} {x : X} {B t ζ : ℝ} {ρ : X → ℝ}

theorem tracks_near_of_decay (hi : Continuous T.symm)
    (hp : ∀ x, 0 < ρ x) (hj : ∀ x, |Real.log (ρ (T x)) - Real.log (ρ x)| ≤ ζ)
    (ht : ζ < t) (hb : 0 < B) (x : X) :
    ∀ᶠ y in 𝓝 x, (∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] y) ≤ B * scale (-t) n) →
      Recurrent.Tracks T ρ x y := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (eventually_mul_scale_lt (div_pos hb (hp x)) (neg_lt_neg ht))
  have hfin : ∀ᶠ y in 𝓝 x, ∀ n ∈ Finset.range N,
      dist (T.symm^[n] x) (T.symm^[n] y) < ρ (T.symm^[n] x) := by
    refine (eventually_all_finset _).mpr fun n _ => ?_
    exact (continuous_const.dist (hi.iterate n)).continuousAt.eventually
      (gt_mem_nhds (by simpa using hp (T.symm^[n] x)))
  filter_upwards [hfin] with y hy
  intro h n
  rcases lt_or_ge n N with hn | hn
  · exact (hy n (Finset.mem_range.mpr hn)).le
  apply (h n).trans
  refine le_trans ?_ (radius_past hp hj x n)
  rw [← div_le_iff₀' (hp x), ← div_mul_eq_mul_div]
  exact (hN n hn).le

theorem disk_tracks {j : S → X} (hi : Continuous T.symm)
    (hp : ∀ x, 0 < ρ x) (hj : ∀ x, |Real.log (ρ (T x)) - Real.log (ρ x)| ≤ ζ)
    (ht : ζ < t) (hb : 0 < B)
    (hf : ∀ s, ‖s‖ ≤ 1 → ∀ n : ℕ,
      dist (T.symm^[n] x) (T.symm^[n] (j s)) ≤ B * scale (-t) n)
    (hl : ∀ s, ‖s‖ ≤ 1 → dist (j s) x ≤ B * ‖s‖) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ s, ‖s‖ ≤ r → Recurrent.Tracks T ρ x (j s) ∧
      ∀ τ < t, j s ∈ leaf T τ x := by
  have hc : Tendsto j (𝓝 0) (𝓝 x) := by
    rw [Metric.tendsto_nhds]
    intro ε he
    filter_upwards [Metric.ball_mem_nhds (0 : S) (lt_min zero_lt_one (div_pos he hb))] with s hs
    rw [mem_ball, dist_zero_right, lt_min_iff] at hs
    exact (hl _ hs.1.le).trans_lt ((lt_div_iff₀' hb).mp hs.2)
  have he := hc.eventually (tracks_near_of_decay hi hp hj ht hb x)
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp he
  refine ⟨min r 1, lt_min hr zero_lt_one, min_le_right _ _, ?_⟩
  intro s hs
  obtain ⟨hr', hs'⟩ := le_min_iff.mp hs
  have hmem : s ∈ closedBall (0 : S) r := by simpa using hr'
  refine ⟨hsub hmem (hf s hs'), fun τ hτ => mem_iff_exp_bound.mpr
    ⟨t, hτ, B, hb.le, Eventually.of_forall fun n => ?_⟩⟩
  rw [mul_comm (-t)]
  exact hf s hs' n

end LedrappierYoung
