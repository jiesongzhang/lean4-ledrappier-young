import LedrappierYoung.DiskFormula
import LedrappierYoung.FiniteObservation

/-!
# The hyperbolic entropy formula with local equality on disks

All levels are built from the same observation. No regularity of a
Lyapunov radius along a leaf is assumed. The finite-alphabet variant
uses uniform contraction of close pasts.
-/

open MeasureTheory Set Filter ErgodicTheory Metric
open InvariantGraphs InvariantGraphs.LedrappierYoung ErgodicTheory.Entropy
open scoped Matrix.Norms.L2Operator NNReal

namespace LedrappierYoung

open Recurrent

variable {X : Type} [MeasurableSpace X] [MetricSpace X] {μ : Measure X}
    {d k : ℕ} {T : X ≃ᵐ X} {A : X → Matrix (Fin d) (Fin d) ℝ}
    {U : Set X} {lam : Fin k → ℝ} {rank : Finset (Fin k) → ℕ}
    {E : Fin k → X → Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    {D : X → Set X} {p : X → X → EuclideanSpace ℝ (Fin d)}
    {f : X → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {B K M α u ζ : ℝ} {q : ℕ} {τ χ t : ℕ → ℝ} {idx : ℕ → Fin k}

local notation "mat" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)

theorem PositiveCuts.clearance_rate {ℓ : ℝ} (H : PositiveCuts lam q τ χ t idx ℓ) :
    ∃ β : ℝ, 0 < β ∧ ∀ i, i < q → β < χ (i+1) := by
  let S := Finset.range q
  obtain ⟨i, hi, hmin⟩ := S.exists_min_image (fun i => χ (i+1))
    (Finset.nonempty_range_iff.mpr (ne_of_gt H.count))
  have hpos := (max_lt_iff.mp (H.gap _ (Finset.mem_range.mp hi))).1
  exact ⟨_, half_pos hpos, fun j hj =>
    (half_lt_self hpos).trans_le (hmin _ (Finset.mem_range.mpr hj))⟩

theorem SpectralCuts.clearance_rate {ℓ : ℝ} (H : SpectralCuts lam q τ χ t idx ℓ) :
    ∃ β : ℝ, 0 < β ∧ ∀ i, i < q → β < χ (i+1) :=
  H.toPositiveCuts.clearance_rate

variable [IsProbabilityMeasure μ] [CompactSpace X] [BorelSpace X]

namespace RegularSplitting

variable (R : RegularSplitting μ T A U k lam E rank)
include R

/-- A common conull core and a common past, with two-sided local disk
agreement for every positive exponent, including the last one. -/
theorem subordinate_entropy_dimension (ht : Ergodic T μ)
    (hT : Continuous T) (hi : Continuous T.symm)
    (hK : ∀ x, ‖A x‖ ≤ K ∧ ‖(A x)⁻¹‖ ≤ K)
    (P : AmbientCharts T.toEquiv univ D p f B)
    (F : AmbientDerivative univ f (fun x => mat (backwardGen A T x)) M α)
    (hu : 0 < u) (hball : ∀ x, closedBall x u ⊆ D x)
    (hp : ∃ i, 0 < lam i) (hn : ∀ i, lam i ≠ 0) :
    ∃ (m : ℕ) (w : X → ℕ × (Fin m → ℤ)), DiskFormula μ T.toEquiv U lam E rank w := by
  obtain ⟨L, N, m, π, J, J', hL, hN, hπ, hj, hk, P', F'⟩ :=
    R.ambient_data hT hi hK P F hu hball
  have hb (x : X) (_ : x ∈ U) : closedBall x (min u 1) ⊆ D x :=
    (closedBall_subset_closedBall (min_le_left _ _)).trans (hball x)
  have hmesh := HasMesh.of_bilipschitz hπ hj (isCompact_range hπ.continuous).isBounded
  obtain ⟨q, τ, χ, t, idx, H⟩ := spectral_cuts R.strict hp hn (Real.log (max 1 (L:ℝ)))
  obtain ⟨β, hβ, hsmall⟩ := H.clearance_rate
  obtain ⟨w, s, hs, hw, hbr, hc, hd⟩ :=
    R.clear_observation ht (le_max_left _ _) hk P' F' (lt_min hu zero_lt_one)
      (min_le_right _ _) hb hL hN hπ hj H hβ
  exact ⟨m, w, R.disk_formula ht (le_max_left _ _) hk P' F' (lt_min hu zero_lt_one)
    (min_le_right _ _) hb hL hN hmesh H hβ hw hbr hc hs hd hsmall⟩

/-- If the continuous backward derivative has no nonzero bounded
two-sided trajectories, the alphabet can be chosen finite. -/
theorem finite_disk_formula (ht : Ergodic T μ)
    (hT : Continuous T) (hi : Continuous T.symm)
    (hK : ∀ x, ‖A x‖ ≤ K ∧ ‖(A x)⁻¹‖ ≤ K)
    (P : AmbientCharts T.toEquiv univ D p f B)
    (F : AmbientDerivative univ f (fun x => mat (backwardGen A T x)) M α)
    (hu : 0 < u) (hball : ∀ x, closedBall x u ⊆ D x)
    (hc : Continuous fun q : X × EuclideanSpace ℝ (Fin d) => mat (backwardGen A T q.1) q.2)
    (h : NoBounded T.toEquiv (fun x => mat (backwardGen A T x)))
    (hp : ∃ i, 0 < lam i) (hn : ∀ i, lam i ≠ 0) :
    ∃ (m : ℕ) (w : X → Fin m → Bool), DiskFormula μ T.toEquiv U lam E rank w := by
  obtain ⟨L, N, m, π, J, J', hL, hN, hπ, hj, hk, P', F'⟩ :=
    R.ambient_data hT hi hK P F hu hball
  have hb (x : X) (_ : x ∈ U) : closedBall x (min u 1) ⊆ D x :=
    (closedBall_subset_closedBall (min_le_left _ _)).trans (hball x)
  have hmesh := HasMesh.of_bilipschitz hπ hj (isCompact_range hπ.continuous).isBounded
  obtain ⟨q, τ, χ, t, idx, H⟩ := spectral_cuts R.strict hp hn (Real.log (max 1 (L:ℝ)))
  obtain ⟨β, hβ, hsmall⟩ := H.clearance_rate
  have hpast := P.uniformPastContraction F hu hball hi hc h
  obtain ⟨n, w, s, hs, hw, hbr, hd, hclear⟩ :=
    hpast.observation ht.toMeasurePreserving (ht.toMeasurePreserving.symm T)
  exact ⟨n, w, R.disk_formula ht (le_max_left _ _) hk P' F' (lt_min hu zero_lt_one)
    (min_le_right _ _) hb hL hN hmesh H hβ hw hbr (hclear β hβ) hs hd hsmall⟩

end RegularSplitting

/-- Start with a measurable bounded invertible cocycle. The splitting,
disk partitions and conditional dimensions are all outputs. -/
theorem subordinate_entropy_dimension (ht : Ergodic T μ)
    (hT : Continuous T) (hi : Continuous T.symm)
    (hA : ∀ x, (A x).det ≠ 0) (hm : Measurable A)
    (hK : ∀ x, ‖A x‖ ≤ K ∧ ‖(A x)⁻¹‖ ≤ K)
    (P : AmbientCharts T.toEquiv univ D p f B)
    (F : AmbientDerivative univ f (fun x => mat (backwardGen A T x)) M α)
    (hu : 0 < u) (hball : ∀ x, closedBall x u ⊆ D x) :
    ∃ k lam E rank U, RegularSplitting μ T A U k lam E rank ∧
      ((∃ i, 0 < lam i) → (∀ i, lam i ≠ 0) →
        ∃ (m : ℕ) (w : X → ℕ × (Fin m → ℤ)), DiskFormula μ T.toEquiv U lam E rank w) := by
  obtain ⟨k, lam, E, rank, U, R⟩ := bounded_splitting ht A hA hm hK
  exact ⟨k, lam, E, rank, U, R, R.subordinate_entropy_dimension ht hT hi hK P F hu hball⟩

end LedrappierYoung
