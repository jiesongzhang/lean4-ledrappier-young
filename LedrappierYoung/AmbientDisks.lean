import LedrappierYoung.SpectralDisks

/-!
# Local geometry at every positive exponent

Input data are a bounded invertible matrix cocycle and ambient charts
whose backward derivative is the inverse generator. The same splitting
and dimensions work for all choices of rates and accuracy.
-/

open MeasureTheory Metric Set ErgodicTheory
open scoped Matrix.Norms.L2Operator

namespace LedrappierYoung

variable {X : Type} [MeasurableSpace X] [MetricSpace X] {μ : Measure X}
    {d : ℕ} {T : X ≃ᵐ X} {A : X → Matrix (Fin d) (Fin d) ℝ}
    {D : X → Set X} {p : X → X → EuclideanSpace ℝ (Fin d)}
    {f : X → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {K B M α u : ℝ}

/-- The ambient chart criterion. The splitting, band frames, angles,
Lyapunov coordinates, nonlinear error scale and tracking radii are
constructed in the proof. Directions below the chosen gap can include
neutral and contracting directions. -/
theorem spectral_local_estimates [IsProbabilityMeasure μ] (ht : Ergodic T μ)
    (hA : ∀ x, (A x).det ≠ 0) (hm : Measurable A)
    (hK : ∀ x, ‖A x‖ ≤ K ∧ ‖(A x)⁻¹‖ ≤ K)
    (P : AmbientCharts T.toEquiv univ D p f B)
    (F : AmbientDerivative univ f
      (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (backwardGen A T x)) M α)
    (hu : 0 < u) (hball : ∀ x, closedBall x u ⊆ D x) :
    ∃ k lam E rank U, RegularSplitting μ T A U k lam E rank ∧
      ∀ i : Fin k, 0 < lam i → ∀ τ a a' t ζ : ℝ,
        (∀ j < i, t < lam j) → (∀ j > i, lam j < τ) →
        τ < a → a < lam i → lam i < a' → a' < t → 0 < ζ →
        RegularSplitting.LocalEstimates μ T U rank i B (min u 1) τ a a' t ζ := by
  obtain ⟨k, lam, E, rank, U, R⟩ := bounded_splitting ht A hA hm hK
  have P' : AmbientCharts T.toEquiv U D p f B :=
    ⟨P.past, P.coord, P.maps, P.size, fun x _ => P.origin x trivial,
      fun x _ => P.covers x trivial, fun x _ => P.step x trivial, fun x _ => P.read x trivial,
      fun x _ => P.write x trivial⟩
  have F' : AmbientDerivative U f
      (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (backwardGen A T x)) M α :=
    ⟨F.size, F.exponent, fun x _ => F.diff x trivial,
      fun x _ => F.linear x trivial, fun x _ => F.holder x trivial⟩
  have hk (x : X) (_ : x ∈ U) : ‖A x‖ ≤ max 1 K ∧ ‖(A x)⁻¹‖ ≤ max 1 K :=
    ⟨(hK x).1.trans (le_max_right _ _), (hK x).2.trans (le_max_right _ _)⟩
  refine ⟨k, lam, E, rank, U, R, ?_⟩
  intro i hχ τ a a' t ζ
  exact R.local_estimates ht (le_max_left _ _) hk P' F' (lt_min hu zero_lt_one)
    (min_le_right _ _) (fun x _ => (closedBall_subset_closedBall (min_le_left _ _)).trans
      (hball x)) i hχ.le

end LedrappierYoung
