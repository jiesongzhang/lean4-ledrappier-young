import LedrappierYoung.SubexponentialWindow
import LedrappierYoung.WindowBound

/-!
# Bowen tracking for a nonpositive spectrum

Over a window of length n we can afford exp(η n) growth in the
Lyapunov frame. Starting at scale exp(-8η n) also pays for the initial
frame cost and the variation of the admissible chart radius.
-/

open MeasureTheory Metric Set Filter ErgodicTheory
open scoped Topology Matrix.Norms.L2Operator

namespace LedrappierYoung.RegularSplitting

variable {X : Type} [MeasurableSpace X] [MetricSpace X] {μ : Measure X}
    {d k : ℕ} {T : X ≃ᵐ X} {A : X → Matrix (Fin d) (Fin d) ℝ}
    {U : Set X} {lam : Fin k → ℝ} {rank : Finset (Fin k) → ℕ}
    {E : Fin k → X → Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    {D : X → Set X} {p : X → X → EuclideanSpace ℝ (Fin d)}
    {f : X → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {B M α K u : ℝ}

local notation "mat" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)

theorem subexponential_balls [IsProbabilityMeasure μ] (R : RegularSplitting μ T A U k lam E rank)
    (ht : Ergodic T μ) (hK : ∀ x, ‖A x‖ ≤ K ∧ ‖(A x)⁻¹‖ ≤ K)
    (P : AmbientCharts T.symm.toEquiv univ D p f B)
    (F : AmbientDerivative univ f (fun x => mat (A x)) M α)
    (hu : 0 < u) (hball : ∀ x, closedBall x u ⊆ D x) (hn : ∀ i, lam i ≤ 0) :
    ∀ ε : ℝ, 0 < ε → ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop,
      ∀ y ∈ ball x (Real.exp (-(n : ℝ) * ε)), ∀ j : ℕ, j ≤ n →
        dist (T^[j] x) (T^[j] y) ≤ Real.exp (-(n : ℝ) * (ε/2)) := by
  intro ε hε
  let η := ε/8
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨L, c, σ, hc, hL, ⟨G⟩⟩ := R.growth_below hK (fun i => (hn i).trans_lt hη)
  obtain ⟨δ, hd, hd'⟩ := exists_between (show σ < η-c by linarith only [hc])
  obtain ⟨Q, H⟩ := G.frames R.set (fun x h => (R.inv x).mpr h) hd
  let e := Real.exp η - Real.exp (c+δ)
  have he : 0 < e := sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith only [hd']))
  have hi (x : X) : T.symm x ∈ U ↔ x ∈ U := by rw [← R.inv, T.apply_symm_apply]
  obtain ⟨ρ, Y, hY, S⟩ := regular_scale (T := T.symm.toEquiv)
    (ht.toMeasurePreserving.symm T) ht.toMeasurePreserving R.set R.full hi
    H.indexed.measurable_frameCost (fun _ => one_le_frameCost _)
    (fun _ h => G.jump H (G.width.trans_lt hd) h) F.size F.exponent he hη
  have hF : AmbientDerivative univ f (fun x => (L x).toContinuousLinearMap) M α := by
    simp only [hL]
    exact F
  have hB := zero_lt_one.trans_le P.size
  filter_upwards [S.full] with x hx
  have hpos := mul_pos (frameCost_pos (Q x)) hB
  have hρ := S.pos x
  filter_upwards [eventually_mul_scale_lt (inv_pos.mpr hu) (neg_neg_of_pos hε),
      eventually_mul_scale_lt (div_pos hpos hρ) (show -ε < -6*η by unfold η; linarith only [hε]),
      eventually_mul_scale_lt hB (show -5*η < -(ε/2) by unfold η; linarith only [hε])]
    with n h₁ h₂ h₃ y hy j hj
  let s := ρ x * scale (-6*η) n
  have hinit : y ∈ ball x (min u (s / (frameCost (Q x) * B))) := by
    have hstart : dist y x < scale (-ε) n := by
      simpa only [mem_ball, scale, neg_mul, mul_neg] using hy
    rw [mem_ball]
    apply lt_min
    · have h : scale (-ε) n < u := by
        rw [show scale 0 n = 1 by simp [scale], inv_mul_lt_iff₀ hu, mul_one] at h₁
        exact h₁
      exact hstart.trans h
    · refine hstart.trans ((lt_div_iff₀' hpos).mpr ?_)
      rw [div_mul_eq_mul_div, div_lt_iff₀' hρ] at h₂
      exact h₂
  have hscale (l : ℕ) (hl : l ≤ n) :
      s * Real.exp η ^ l ≤ ρ x * scale (-5*η) n := by
    unfold s
    rw [mul_assoc, ← Real.exp_nat_mul, scale, scale, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hρ.le
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl : (l : ℝ) ≤ n) hη.le]
  have hwin (l : ℕ) (hl : l ≤ n) :
      s * Real.exp η ^ l ≤ ρ (T^[l] x) := by
    refine (hscale l hl).trans (le_trans ?_ (S.past x l))
    apply mul_le_mul_of_nonneg_left _ hρ.le
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl : (l : ℝ) ≤ n) hη.le,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hη.le]
  have h := P.tracking_window hF hball H S hY hη he (sub_add_cancel _ _).le hx hwin y hinit j hj
  refine h.trans ((mul_le_mul_of_nonneg_left (hscale j hj) hB.le).trans ?_)
  have hl := mul_le_of_le_one_left (scale_pos (-5*η) n).le (S.small x)
  exact (mul_le_mul_of_nonneg_left hl hB.le).trans (by
    simpa only [scale, neg_mul, mul_neg] using h₃.le)

end LedrappierYoung.RegularSplitting
