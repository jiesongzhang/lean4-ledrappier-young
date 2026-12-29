import LedrappierYoung.OrbitDisk
import LedrappierYoung.TubeLower
import LedrappierYoung.ChordRadius
import LedrappierYoung.IteratedVolume

/-!
# Volume of a backward orbit disk

Measure only the horizontal projections of the disk at successive
times. The cone estimate makes vertical variation harmless. Hölder
variation of the derivative on the shrinking balls gives a summable
sequence of errors in the projected chord estimates.
-/

noncomputable section

open Metric Filter MeasureTheory Set
open scoped ENNReal Topology

namespace LedrappierYoung.MovingChart

local notation "S(" m ")" => EuclideanSpace ℝ (Fin m)

variable {m : ℕ} {X W U : Type} [MetricSpace X]
    [NormedAddCommGroup W] [NormedAddCommGroup U]
    [NormedSpace ℝ W] [NormedSpace ℝ U]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace W] [MeasurableSpace U]
    [CompleteSpace W] [CompleteSpace U] [BorelSpace W] [BorelSpace U]
    [SecondCountableTopology W] [SecondCountableTopology U]
    {G : MovingChart X S(m) W U} {T : X ≃ᵐ X} {Y : Set X}
    {τ a b g η M r κ R α K v : ℝ} {C J : X → ℝ} {μ : Measure X}

/-- The projected map differs from a prescribed linear map by a small
relative error after applying the inverse of that linear map. -/
def HorizontalChords (G : MovingChart X S(m) W U) (T : X ≃ X) (Y : Set X)
    (A : X → S(m) ≃L[ℝ] S(m)) (K α : ℝ) : Prop :=
  ∀ x ∈ Y, ∀ n : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
    ∀ z ∈ closedBall (0 : S(m) × W × U) ρ, ∀ w ∈ closedBall (0 : S(m) × W × U) ρ,
      dist z w = dist z.1 w.1 →
      ‖(A (T.symm^[n] x)).symm ((G.F x n z).1 - (G.F x n w).1) - (z.1 - w.1)‖ ≤
        K * ρ ^ α * dist z.1 w.1

set_option maxHeartbeats 900000 in
theorem Atlas.tube_lower (H : G.Atlas T.toEquiv Y Eq g η M C)
    (D : G.Estimates Y τ a b g η r κ R)
    (hY : ∀ᵐ x ∂μ, x ∈ Y) (hg : 0 < g) (hv : v + η ≤ g)
    (hzero : ∀ x ∈ Y, ∀ n, G.centre T.toEquiv x n = 0)
    (hread : ∀ x ∈ Y, ∀ n, ∀ y ∈ G.domain x n, ∀ z ∈ G.domain x n,
      dist (G.read x n y) (G.read x n z) ≤ C (T.symm^[n] x) * dist y z)
    {A : X → S(m) ≃L[ℝ] S(m)} (hK : 0 < K) (hα : 0 < α)
    (hch : G.HorizontalChords T.toEquiv Y A K α)
    (htel : ∀ x ∈ Y, ∃ p : ℝ, ∀ n : ℕ, -birkhoffSum T J n (T.symm^[n] x) - p ≤
      ∑ j ∈ Finset.range n, blockLog (A (T.symm^[j] x))) :
    TubeLower μ T v m J := by
  refine ⟨fun y => (m : ℝ) * Real.log (C y), measurable_const.mul H.distortion_meas.log, ?_⟩
  filter_upwards [hY] with x hx δ hδ
  obtain ⟨p, hp⟩ := htel x hx
  obtain ⟨j, _, hj, hj0, hjn, hproj⟩ := H.orbit_disk D hx (hzero x hx)
  have hM := zero_lt_one.trans_le H.size
  obtain ⟨s, hs, hs1, hsδ, hρ, he, hsum⟩ := chord_radius hα hg zero_lt_one hK hM hδ
  simp only [mul_one] at he hsum
  let I := ball (0 : S(m)) s
  let w (n : ℕ) (u : I) := G.path T.toEquiv x (j u) n
  let f (n : ℕ) (u : I) := (w n u).1
  let e (n : ℕ) := K * (scale (-g) n * s) ^ α
  have hsmall (u : I) : ‖(u : S(m))‖ ≤ s := by simpa using (mem_ball.mp u.property).le
  have hu (u : I) := (hsmall u).trans hs1
  have hw (n : ℕ) (u : I) : w n u ∈ closedBall 0 (scale (-g) n * s) := by
    rw [mem_closedBall, dist_zero_right]
    exact (hjn n _ (hu u)).trans (mul_le_mul_of_nonneg_left (hsmall u) (scale_pos _ _).le)
  have hchord (n : ℕ) (u t : I) :
      ‖(A (T.symm^[n] x)).symm (f (n+1) u - f (n+1) t) - (f n u - f n t)‖ ≤
        e n * dist (f n u) (f n t) := by
    have h := hch x hx n _ (hρ n).1 (hρ n).2 _ (hw n u) _ (hw n t)
      (hproj n _ (hu u) _ (hu t))
    have hstep (a : I) : G.F x n (w n a) = w (n+1) a :=
      H.mapped hx (hj _ (hu a)).1 n
    rw [hstep, hstep] at h
    exact h
  have hvol := range_volume_pos_of_ball (u := f 0) hs fun u => hj0 _ (hu u)
  obtain ⟨D₀, hD⟩ := iterated_volume (u := f) (A := fun n => A (T.symm^[n] x))
    (e := e) (fun n => (he n).1) (fun n => (he n).2) hchord hsum hvol
  have hd (n : ℕ) (u : S(m)) (hball : u ∈ I) :
      dist (T.symm^[n] x) (T.symm^[n] (j u)) ≤ δ * scale (-v) n := by
    have hb := H.inverse_bound x hx n _ (H.native x hx n) _ ((hj _ (hu ⟨u,hball⟩)).1 n)
    have hdist : dist (G.centre T.toEquiv x n) (w n ⟨u, hball⟩) ≤ scale (-g) n * s := by
      rw [hzero x hx n, dist_comm]
      exact mem_closedBall.mp (hw n _)
    exact hb.trans ((mul_le_mul_of_nonneg_left hdist (mul_pos hM (scale_pos _ _)).le).trans
      (chord_tracking hv hM hs hsδ n))
  refine ⟨p + D₀, fun n => ?_⟩
  let y (u : I) := T.symm^[n] (j u)
  have hread' (u t : I) : dist (f n u) (f n t) ≤ C (T.symm^[n] x) * dist (y u) (y t) := by
    rw [show dist (f n u) (f n t) = dist (w n u) (w n t) from
      (hproj n _ (hu u) _ (hu t)).symm]
    exact hread x hx n _ ((hj _ (hu u)).1 n) _ ((hj _ (hu t)).1 n)
  have hcmp := range_volume_le (hM.trans_le (H.distortion _)) hread'
  refine le_trans ?_ (hcmp.trans (measure_mono (range_subset_pullTube (T := T.toEquiv)
    (r := s) (j := j) hd n)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hD n) bot_le)
  rw [evol_mul]
  apply evol_mono
  linarith only [hp n]

end LedrappierYoung.MovingChart
