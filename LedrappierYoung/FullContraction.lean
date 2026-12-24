import LedrappierYoung.NegativeGrowth
import LedrappierYoung.ContractingBall

/-!
# All exponents negative

For almost every centre a whole ambient ball contracts at a common
exponential rate. The radius is allowed to depend on the centre.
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

theorem contracting_balls [IsProbabilityMeasure μ] (R : RegularSplitting μ T A U k lam E rank)
    (ht : Ergodic T μ) (hK : ∀ x, ‖A x‖ ≤ K ∧ ‖(A x)⁻¹‖ ≤ K)
    (P : AmbientCharts T.symm.toEquiv univ D p f B)
    (F : AmbientDerivative univ f (fun x => mat (A x)) M α)
    (hu : 0 < u) (hball : ∀ x, closedBall x u ⊆ D x) (hn : ∀ i, lam i < 0) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ᵐ x ∂μ, ∃ r : ℝ, 0 < r ∧ ∀ y ∈ ball x r, ∀ n : ℕ,
      dist (T^[n] x) (T^[n] y) ≤ B * q ^ n := by
  obtain ⟨L, c, σ, hc, hL, ⟨G⟩⟩ := R.negative_growth hK hn
  obtain ⟨δ, hd, hd'⟩ := exists_between (show σ < -c by linarith only [hc])
  obtain ⟨Q, H⟩ := G.frames R.set (fun x h => (R.inv x).mpr h) hd
  let η := -(c+δ)/2
  have hη : 0 < η := by unfold η; linarith only [hd']
  let ε := Real.exp (-η) - Real.exp (c+δ)
  have he : 0 < ε := sub_pos.mpr (Real.exp_lt_exp.mpr (by unfold η; linarith only [hd']))
  have hi (x : X) : T.symm x ∈ U ↔ x ∈ U := by rw [← R.inv, T.apply_symm_apply]
  obtain ⟨ρ, Y, hY, S⟩ := regular_scale (T := T.symm.toEquiv)
    (ht.toMeasurePreserving.symm T) ht.toMeasurePreserving R.set R.full hi
    H.indexed.measurable_frameCost (fun _ => one_le_frameCost _)
    (fun _ h => G.jump H (G.width.trans_lt hd) h) F.size F.exponent he hη
  have hF : AmbientDerivative univ f (fun x => (L x).toContinuousLinearMap) M α := by
    simp only [hL]
    exact F
  refine ⟨Real.exp (-η), Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_neg_of_pos hη), ?_⟩
  filter_upwards [S.full] with x hx
  obtain ⟨r, hr, h⟩ := P.contracting_ball hF hu hball H S hY hη he (sub_add_cancel _ _).le hx
  refine ⟨r, hr, fun y hy n => (h y hy n).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (by positivity) (S.small x)) (zero_le_one.trans P.size)

theorem full_contraction [IsProbabilityMeasure μ] (R : RegularSplitting μ T A U k lam E rank)
    (ht : Ergodic T μ) (hK : ∀ x, ‖A x‖ ≤ K ∧ ‖(A x)⁻¹‖ ≤ K)
    (P : AmbientCharts T.symm.toEquiv univ D p f B)
    (F : AmbientDerivative univ f (fun x => mat (A x)) M α)
    (hu : 0 < u) (hball : ∀ x, closedBall x u ⊆ D x) (hn : ∀ i, lam i < 0) :
    ∀ᵐ x ∂μ, ∃ r : ℝ, 0 < r ∧ ∀ y ∈ ball x r,
      Tendsto (fun n : ℕ => dist (T^[n] x) (T^[n] y)) atTop (𝓝 0) := by
  obtain ⟨q, hq, hq', h⟩ := R.contracting_balls ht hK P F hu hball hn
  have htend := (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').const_mul B
  rw [mul_zero] at htend
  filter_upwards [h] with x hx
  obtain ⟨r, hr, hxy⟩ := hx
  exact ⟨r, hr, fun y hy => squeeze_zero (fun _ => dist_nonneg) (hxy y hy) htend⟩

end LedrappierYoung.RegularSplitting
