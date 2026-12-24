import LedrappierYoung.CrossOrbit
import LedrappierYoung.WeightedUpdate

/-!
# Intersections with a prescribed fast coordinate

Solve the backward chart equations in a shrinking neighbourhood of
each reference orbit. The unknowns are rescaled displacements. The
boundary condition can vary measurably with the reference orbit.
-/

open MeasureTheory Metric

namespace LedrappierYoung

variable {X S V : Type} [MeasurableSpace X]
    [NormedAddCommGroup S] [NormedAddCommGroup V] [NormedSpace ℝ S] [NormedSpace ℝ V]

omit [MeasurableSpace X] in
theorem offset_mem {u : S × V} (g : ℝ) (n : ℕ) (z : S × V) (hu : ‖u‖ ≤ 1) :
    offset g n z u ∈ closedBall z (scale (-g) n) := by
  have hd := offset_dist g n z u 0
  have hz : offset g n z 0 = z := by simp [offset]
  rw [hz, dist_zero_right] at hd
  exact mem_closedBall.mpr (hd.trans_le (mul_le_of_le_one_right (scale_pos _ _).le hu))

/-- The two contraction margins after rescaling. The second bound uses
the inverse linear part on the complement of the fast direction. -/
structure WeightGap (g r κ R : ℝ) : Prop where
  fast : g < r
  nonneg : 0 ≤ κ
  vertical : κ + R * Real.exp (-g) < 1

variable [CompleteSpace S] [CompleteSpace V] [MeasurableSpace S] [MeasurableSpace V]
    [BorelSpace S] [BorelSpace V] [SecondCountableTopology S] [SecondCountableTopology V]

/-- The orbit through the new horizontal coordinate is unique among
solutions in the weighted unit ball. No global extension of the local
Lipschitz bounds is needed. -/
theorem weighted_orbit {A : Set X} (hA : MeasurableSet A)
    {F : X → ℕ → S × V → S × V} {B : X → ℕ → V →L[ℝ] V} {z : X → ℕ → S × V}
    {g r κ R : ℝ} (gap : WeightGap g r κ R)
    (hm : ∀ n, Measurable fun x => z x n)
    (hmF : ∀ n (u : X → S × V), Measurable u → Measurable fun x => F x n (u x))
    (hmB : ∀ n (u : X → V), Measurable u → Measurable fun x => B x n (u x))
    (hz : ∀ x ∈ A, ∀ n, F x n (z x n) = z x (n+1))
    (hinj : ∀ x ∈ A, ∀ n, Function.Injective (B x n))
    (hR : ∀ x ∈ A, ∀ n, ‖B x n‖ ≤ R)
    (hstep : ∀ x ∈ A, ∀ n, ∀ u ∈ closedBall (z x n) (scale (-g) n),
      ∀ v ∈ closedBall (z x n) (scale (-g) n),
        dist (F x n u).1 (F x n v).1 ≤ Real.exp (-r) * dist u v ∧
        dist (u.2 - B x n (F x n u).2) (v.2 - B x n (F x n v).2) ≤ κ * dist u v)
    {s : X → S} (hs : Measurable s) (hb : ∀ x ∈ A, ‖s x‖ ≤ 1) :
    ∃ w : X → ℕ → S × V, (∀ n, Measurable fun x => w x n) ∧
      ∀ x ∈ A, (∀ n, ‖w x n‖ ≤ 1) ∧ (w x 0).1 = s x ∧
        (∀ n, F x n (offset g n (z x n) (w x n)) = offset g (n+1) (z x (n+1)) (w x (n+1))) ∧
        ∀ v : ℕ → S × V, (∀ n, ‖v n‖ ≤ 1) → (v 0).1 = s x →
          (∀ n, F x n (offset g n (z x n) (v n)) = offset g (n+1) (z x (n+1)) (v (n+1))) →
          v = w x := by
  let P (x : X) (n : ℕ) :=
    weightedUpdate (F x n) (B x n) g n (z x n) (z x (n+1))
  have hP (n : ℕ) (u v : X → S × V) (hu : Measurable u) (hv : Measurable v) :
      Measurable fun x => P x n (u x) (v x) := by
    have h₁ : Measurable fun x => offset g n (z x n) (u x) :=
      (hm n).add ((measurable_const (a := scale (-g) n)).smul hu)
    have h₂ : Measurable fun x => offset g (n+1) (z x (n+1)) (v x) :=
      (hm (n+1)).add ((measurable_const (a := scale (-g) (n+1))).smul hv)
    have hf := hmF n _ h₁
    exact ((measurable_const (a := scale g (n+1))).smul (hf.fst.sub (hm (n+1)).fst)).prodMk
      ((measurable_const (a := scale g n)).smul (((h₁.snd.sub (hmB n _ hf.snd)).add
        (hmB n _ h₂.snd)).sub (hm n).snd))
  obtain ⟨w, hw, hw'⟩ := cross_orbit hA P s hs hP hb
    (fun x hx n => weightedUpdate_zero (hz x hx n)) (by
      intro x hx
      refine ⟨max (Real.exp (g-r)) (κ + R * Real.exp (-g)),
        (Real.exp_pos _).le.trans (le_max_left _ _),
        max_lt (Real.exp_lt_one_iff.mpr (sub_neg.mpr gap.fast)) gap.vertical, ?_⟩
      intro n u v u' v' hu hu' d _ hd hd'
      obtain ⟨hf, he⟩ := hstep x hx n _ (offset_mem _ _ _ hu) _ (offset_mem _ _ _ hu')
      exact weightedUpdate_dist gap.nonneg (hR x hx n) hd hd' hf he)
  refine ⟨w, hw, fun x hx => ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hw' x hx
  exact ⟨h₁, h₂, fun n => (weightedUpdate_eq (hinj x hx n)).mp (h₃ n),
    fun v hv hv0 he => h₄ v hv hv0 fun n => (weightedUpdate_eq (hinj x hx n)).mpr (he n)⟩

end LedrappierYoung
