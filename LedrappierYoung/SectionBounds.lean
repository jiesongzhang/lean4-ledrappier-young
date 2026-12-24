import LedrappierYoung.ChartDecay

/-!
# Backward estimates from a transverse section

Move the endpoints of a chord to a transverse section along fast leaves.
The section distance estimates transfer to the original chord with an
additive error at the fast scale. All four estimates are local to this
pair of points and their representatives.
-/

open Filter SmoothDynamics.FastLeaves
open scoped Topology

namespace LedrappierYoung

variable {X : Type} [MetricSpace X] {T : X ≃ X} {x y u v : X} {τ r D a b f C : ℝ}

/-- Retain the initial chord length in the backward contraction estimate.
The upper distortion bound at time zero controls the initial chart norm. -/
theorem ChartDecay.lip (H : ChartDecay T x y τ r C) (hy : y ∈ leaf T τ x) (n : ℕ) :
    dist (T.symm^[n] x) (T.symm^[n] y) ≤ C * scale (-r) n * dist x y := by
  obtain ⟨_, hgap, η, s, u, hη, hs, hu, _, hout, hin, hfast, hslow⟩ := H
  have ht := (weighted_dist_tendsto_zero hy).const_mul C
  rw [mul_zero] at ht
  have hlim : Tendsto (fun j => scale (τ - η) j * max (s j) (u j)) atTop (𝓝 0) := by
    refine squeeze_zero (fun j => mul_nonneg (scale_pos _ _).le
      ((hs j).trans (le_max_left _ _))) ?_ ht
    intro j
    refine (mul_le_mul_of_nonneg_left (hin j) (scale_pos (τ - η) j).le).trans_eq ?_
    rw [mul_assoc C, mul_left_comm, ← mul_assoc (scale (τ - η) j),
      scale, scale, ← Real.exp_add, show (j : ℝ) * (τ - η) + j * η = τ * j by ring]
  have h0 : max (s 0) (u 0) ≤ C * dist x y := by simpa [scale] using hin 0
  have hdecay := cross_decay (show τ - η < r + η by linarith) hs hu hfast hslow hlim n
  calc
    _ ≤ scale η n * max (s n) (u n) := hout n
    _ ≤ scale η n * (C * dist x y * scale (-(r + η)) n) :=
      mul_le_mul_of_nonneg_left (hdecay.trans
        (mul_le_mul_of_nonneg_right h0 (scale_pos _ _).le)) (scale_pos _ _).le
    _ = _ := by
      rw [mul_left_comm, scale, scale, scale, ← Real.exp_add,
        show (n : ℝ) * η + n * -(r + η) = n * -r by ring, mul_right_comm]

/-- The points `u,v` represent `x,y` on a section and `D` is the distance
between their transverse coordinates. Typically `0 < a ≤ b < f`. -/
structure SectionControl (T : X ≃ X) (x y u v : X) (D a b f C : ℝ) : Prop where
  nonneg : 0 ≤ D
  left : ∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] u) ≤ C * scale (-f) n
  right : ∀ n : ℕ, dist (T.symm^[n] y) (T.symm^[n] v) ≤ C * scale (-f) n
  upper : ∀ n : ℕ, dist (T.symm^[n] u) (T.symm^[n] v) ≤ C * scale (-a) n * D
  lower : ∀ n : ℕ, D ≤ C * scale b n * dist (T.symm^[n] u) (T.symm^[n] v)

/-- The section estimates imply both chord inequalities with a common constant. -/
theorem SectionControl.bounds (H : SectionControl T x y u v D a b f C) (hc : 1 ≤ C) :
    ∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] y) ≤
      (4 * C ^ 2) * (scale (-a) n * D + scale (-f) n) ∧
      D ≤ (4 * C ^ 2) * scale b n *
        (dist (T.symm^[n] x) (T.symm^[n] y) + scale (-f) n) := by
  intro n
  have hC : C ≤ 4 * C ^ 2 := by nlinarith
  have h₂ : 2 * C ≤ 4 * C ^ 2 := by nlinarith
  have h₃ : 2 * C ^ 2 ≤ 4 * C ^ 2 := by nlinarith [sq_nonneg C]
  have hF := (scale_pos (-f) n).le
  have hB := (scale_pos b n).le
  constructor
  · have hu := dist_triangle4_right (T.symm^[n] x) (T.symm^[n] y) (T.symm^[n] u) (T.symm^[n] v)
    linarith only [hu, H.left n, H.right n, H.upper n, mul_le_mul_of_nonneg_right h₂ hF,
      mul_le_mul_of_nonneg_right hC (mul_nonneg (scale_pos (-a) n).le H.nonneg)]
  · have hl := dist_triangle4_left (T.symm^[n] x) (T.symm^[n] y) (T.symm^[n] u) (T.symm^[n] v)
    have hsum := hl.trans (add_le_add le_rfl (add_le_add (H.left n) (H.right n)))
    refine (H.lower n).trans ((mul_le_mul_of_nonneg_left hsum
      (mul_nonneg (zero_le_one.trans hc) hB)).trans ?_)
    have hd := dist_nonneg (x := T.symm^[n] x) (y := T.symm^[n] y)
    linarith only [mul_le_mul_of_nonneg_right hC (mul_nonneg hB hd),
      mul_le_mul_of_nonneg_right h₃ (mul_nonneg hB hF)]

end LedrappierYoung
