import LedrappierYoung.SectionBounds

/-!
# One-step criteria for transverse section estimates

A chord initially dominated by the slow component stays in that cone
under the backward dynamics. The slow component therefore supplies a
lower bound at every time. A separate coarse chart controls the upper
bound for the whole chord.
-/

namespace LedrappierYoung

/-- A slow-dominated initial chord remains slow-dominated. It suffices to
check the two one-step estimates inside the cone. -/
theorem cross_lower {s w : ℕ → ℝ} {r t : ℝ} (ht : t < r)
    (hw : ∀ n, 0 ≤ w n) (h0 : s 0 ≤ w 0)
    (hfast : ∀ n, s n ≤ w n → s (n + 1) ≤ Real.exp (-r) * w n)
    (hslow : ∀ n, s n ≤ w n → w n ≤ Real.exp t * max (s (n + 1)) (w (n + 1))) :
    ∀ n, s n ≤ w n ∧ w 0 ≤ scale t n * w n := by
  intro n
  induction n with
  | zero => exact ⟨h0, by simp [scale]⟩
  | succ n ih =>
    have h := hslow n ih.1
    have he : s (n + 1) ≤ w (n + 1) := by
      by_contra! hgt
      have hle := (hfast n ih.1).trans (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)
      rw [max_eq_left hgt.le, ← mul_assoc, ← Real.exp_add] at hle
      exact (mul_lt_of_lt_one_left ((hw _).trans_lt hgt)
        (Real.exp_lt_one_iff.mpr (show -r + t < 0 by linarith))).not_ge hle
    rw [max_eq_right he] at h
    refine ⟨he, ih.2.trans ?_⟩
    rw [scale, scale, Nat.cast_succ, add_mul, one_mul, Real.exp_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le

variable {X : Type} [MetricSpace X] {T : X ≃ X} {x y u v : X} {D a b f C : ℝ}

/-- The slow chart component `w` controls the transverse coordinate
distance `D` initially. A loss of rate `η` in comparison with the ambient
metric is compensated by the one-step exponent `b - η`. -/
def SectionSeparation (T : X ≃ X) (u v : X) (D b C : ℝ) : Prop :=
  ∃ (η r : ℝ) (s w : ℕ → ℝ), b - η < r ∧ (∀ n, 0 ≤ w n) ∧ s 0 ≤ w 0 ∧ D ≤ w 0 ∧
    (∀ n, w n ≤ C * scale η n * dist (T.symm^[n] u) (T.symm^[n] v)) ∧
    (∀ n, s n ≤ w n → s (n + 1) ≤ Real.exp (-r) * w n) ∧
    (∀ n, s n ≤ w n → w n ≤ Real.exp (b - η) * max (s (n + 1)) (w (n + 1)))

theorem SectionSeparation.lower (H : SectionSeparation T u v D b C) (n : ℕ) :
    D ≤ C * scale b n * dist (T.symm^[n] u) (T.symm^[n] v) := by
  obtain ⟨η, r, s, w, ht, hw, h0, hD, hchart, hfast, hslow⟩ := H
  have h := (cross_lower ht hw h0 hfast hslow n).2
  refine (hD.trans h).trans ((mul_le_mul_of_nonneg_left (hchart n) (scale_pos _ _).le).trans_eq ?_)
  rw [← mul_assoc, mul_left_comm (scale (b - η) n), scale, scale, scale, ← Real.exp_add,
    show (n : ℝ) * (b - η) + n * η = n * b by ring]

open SmoothDynamics.FastLeaves

/-- One-step chart data for the two fast chords and the section chord.
The coarse chart may use its own constant `A`, with the initial comparison
to `D` absorbing this constant. -/
structure SectionCone (T : X ≃ X) (x y u v : X) (D a b f C : ℝ) : Prop where
  nonneg : 0 ≤ D
  left : ∃ σ, u ∈ leaf T σ x ∧ ChartDecay T x u σ f C
  right : ∃ σ, v ∈ leaf T σ y ∧ ChartDecay T y v σ f C
  coarse : ∃ τ A, v ∈ leaf T τ u ∧ ChartDecay T u v τ a A ∧ A * dist u v ≤ C * D
  separation : SectionSeparation T u v D b C

theorem SectionCone.control (H : SectionCone T x y u v D a b f C) :
    SectionControl T x y u v D a b f C := by
  obtain ⟨_, hu, hx⟩ := H.left
  obtain ⟨_, hv, hy⟩ := H.right
  obtain ⟨_, A, huv, hcoarse, hD⟩ := H.coarse
  refine ⟨H.nonneg, hx.bound hu, hy.bound hv, fun n => ?_, H.separation.lower⟩
  refine (hcoarse.lip huv n).trans ?_
  rw [mul_right_comm A, mul_right_comm C]
  exact mul_le_mul_of_nonneg_right hD (scale_pos _ _).le

/-- Both inequalities for the original chord follow from the cone data. -/
theorem SectionCone.bounds (H : SectionCone T x y u v D a b f C) (hc : 1 ≤ C) :
    ∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] y) ≤
      (4 * C ^ 2) * (scale (-a) n * D + scale (-f) n) ∧
      D ≤ (4 * C ^ 2) * scale b n *
        (dist (T.symm^[n] x) (T.symm^[n] y) + scale (-f) n) :=
  H.control.bounds hc

end LedrappierYoung
