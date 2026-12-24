import LedrappierYoung.SectionCone

/-!
# Two backward chords for an entropy increment

Write D for the distance on a transversal. The same ambient chord
admits upper estimates from its initial size and from D. Both allow
an additive fast error. The lower estimate uses the slower component of
the chord on the transversal.
-/

open SmoothDynamics.FastLeaves

namespace LedrappierYoung

variable {X : Type} [MetricSpace X] {T : X ≃ X} {x y u v : X} {D a b f C : ℝ}

structure BackwardControl (T : X ≃ X) (x y : X) (D a b f C : ℝ) : Prop where
  ambient : ∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] y) ≤
    C * (scale (-a) n * dist x y + scale (-f) n)
  upper : ∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] y) ≤
    C * (scale (-a) n * D + scale (-f) n)
  lower : ∀ n : ℕ, D ≤ C * scale b n * (dist (T.symm^[n] x) (T.symm^[n] y) + scale (-f) n)

/-- Comparing a chord and its two fast displacements needs no regularity
of the holonomy between successive sections. -/
theorem SectionCone.backward (H : SectionCone T x y u v D a b f C) (hc : 1 ≤ C)
    {τ : ℝ} (hy : y ∈ leaf T τ x) (hd : ChartDecay T x y τ a C) :
    BackwardControl T x y D a b f (4 * C ^ 2) := by
  refine ⟨fun n => ?_, fun n => (H.bounds hc n).1, fun n => (H.bounds hc n).2⟩
  refine (hd.lip hy n).trans ?_
  rw [mul_assoc]
  exact mul_le_mul (by nlinarith) (le_add_of_nonneg_right (scale_pos _ _).le)
    (mul_nonneg (scale_pos _ _).le dist_nonneg) (by positivity)

end LedrappierYoung
