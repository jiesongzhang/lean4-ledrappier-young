import LedrappierYoung.SpectralWindows
import LedrappierYoung.TubeObservation
import LedrappierYoung.HyperbolicFlag
import LedrappierYoung.InclusiveDisk
import LedrappierYoung.AtomDisk

/-!
# An observed past with relative disk interiors at every positive level

At the last positive level choose one compact block, then record returns
to a tube about it. A single clearance rate below the smallest positive
exponent leaves room for the disk construction at all levels.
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

variable [IsProbabilityMeasure μ] [CompactSpace X] [BorelSpace X]

namespace RegularSplitting

variable (R : RegularSplitting μ T A U k lam E rank)
    {L N J K' : ℝ≥0} {m : ℕ} {π : X → Fin m → ℝ}

include R in
/-- Fixed cutoffs, varying mesh. The tube rate is half the desired
clearance exponent. -/
theorem clear_observation (ht : Ergodic T μ)
    (hk : 1 ≤ K) (hK : ∀ x ∈ U, ‖A x‖ ≤ K ∧ ‖(A x)⁻¹‖ ≤ K)
    (P : AmbientCharts T.toEquiv U D p f B)
    (F : AmbientDerivative U f (fun x => mat (backwardGen A T x)) M α)
    (hu : 0 < u) (hs : u ≤ 1) (hball : ∀ x ∈ U, closedBall x u ⊆ D x)
    (hT : LipschitzWith L T) (hback : LipschitzWith N T.symm)
    (hπ : LipschitzWith K' π) (hj : AntilipschitzWith J π)
    (H : SpectralCuts lam q τ χ t idx (Real.log (max 1 (L:ℝ)))) {β : ℝ} (hβ : 0 < β) :
    ∃ (w : X → ℕ × (Fin m → ℤ)) (s : ℝ), 0 < s ∧ Measurable w ∧
      BoundedBranches T.toEquiv w ∧ ClearPast μ T.toEquiv w univ β ∧
      PastDecay μ T.toEquiv w s := by
  obtain ⟨i, hi⟩ : ∃ i, i + 1 = q := ⟨q - 1, by have := H.count; omega⟩
  have hi' : i < q := by omega
  have htau : τ (i+1) < 0 := hi.symm ▸ H.last
  have hχ := (max_lt_iff.mp (H.gap i hi')).1
  have hgap := (H.above i hi').trans (H.margin i hi')
  rw [H.rates i hi'] at hχ hgap
  obtain ⟨Z, r, a, n, hZ, hm, hr, ha, hw⟩ :=
    R.tube_windows ht hk hK P F hu hs hball (idx i) hχ
      (H.faster i hi') (H.slower i hi') hgap htau (half_pos hβ)
  obtain ⟨w, hw', hbr, hc, hd⟩ := hw.observation (Ergodic.symm (e := T) ht) hT hback
    hπ hj hZ hm hr (half_pos hβ) ha (half_lt_self hβ)
  exact ⟨w, a, ha, hw', hbr, hc, hd⟩

include R in
/-- Clearance and the tower description give the same disks for either
sign of the terminal cutoff. -/
theorem disks_of_tower {I : Type} {w : X → I}
    (ht : Ergodic T μ)
    (hk : 1 ≤ K) (hK : ∀ x ∈ U, ‖A x‖ ≤ K ∧ ‖(A x)⁻¹‖ ≤ K)
    (P : AmbientCharts T.toEquiv U D p f B)
    (F : AmbientDerivative U f (fun x => mat (backwardGen A T x)) M α)
    (hu : 0 < u) (hs : u ≤ 1) (hball : ∀ x ∈ U, closedBall x u ⊆ D x)
    (hi : Continuous T.symm) {ℓ : ℝ} (H : PositiveCuts lam q τ χ t idx ℓ)
    {β : ℝ} (hβ : 0 < β) (hc : ClearPast μ T.toEquiv w univ β)
    {V W : Set X} {A' : ℕ → Label X} (hW : Tower μ T.toEquiv w V q τ χ W A') :
    ∀ i, i < q → ∀ u, max β (τ (i+1)) < u → u < χ (i+1) →
      SubordinateAt μ T.toEquiv W (A' (i+1)) u ∧
      ∀ᵐ x ∂μ, AtomDisk T.toEquiv W (A' (i+1)) u
        (EuclideanSpace ℝ (Fin (rank (Finset.Iic (idx i))))) x := by
  intro i hiq f₀ hf hf'
  obtain ⟨v, hfv, hv⟩ := exists_between hf'
  have hei : Ergodic T.toEquiv.symm μ := Ergodic.symm (e := T) ht
  have hbc : ClearPast μ T.toEquiv w V f₀ := by
    filter_upwards [hc.mono (max_lt_iff.mp hf).1.le] with x hx
    obtain ⟨r, hr, he⟩ := hx
    exact ⟨r, hr, fun y _ => he y trivial⟩
  refine ⟨hW.subordinate hei _ (Nat.succ_pos i) hiq (max_lt_iff.mp hf).2.le hf' hbc, ?_⟩
  have hv' := hv
  rw [H.rates i hiq] at hv'
  have hD := R.inclusive_disk ht hk hK P F hu hs hball hi (idx i)
    (H.slower i hiq) (max_lt (hβ.trans (max_lt_iff.mp hf).1) (max_lt_iff.mp hf).2) hfv hv'
  exact hW.atom_disk hei hi hc hβ _ (Nat.succ_pos i) hiq hf hfv hv
    (mul_pos (by norm_num) (zero_lt_one.trans_le P.size)) hD

include R in
/-- The levels can be read from any countable observation with these two
metric properties. This also covers a finite observation when the map
contracts all sufficiently close backward orbit pairs. -/
theorem disk_flag {I : Type} [MeasurableSpace I] [StandardBorelSpace I] [Countable I]
    (ht : Ergodic T μ)
    (hk : 1 ≤ K) (hK : ∀ x ∈ U, ‖A x‖ ≤ K ∧ ‖(A x)⁻¹‖ ≤ K)
    (P : AmbientCharts T.toEquiv U D p f B)
    (F : AmbientDerivative U f (fun x => mat (backwardGen A T x)) M α)
    (hu : 0 < u) (hs : u ≤ 1) (hball : ∀ x ∈ U, closedBall x u ⊆ D x)
    (hT : LipschitzWith L T) (hi : LipschitzWith N T.symm) (hmesh : HasMesh X)
    (H : SpectralCuts lam q τ χ t idx (Real.log (max 1 (L:ℝ))))
    {β s : ℝ} (hβ : 0 < β)
    {w : X → I} (hw : Measurable w) (hbr : BoundedBranches T.toEquiv w)
    (hc : ClearPast μ T.toEquiv w univ β) (hs₀ : 0 < s) (hd : PastDecay μ T.toEquiv w s) :
    ∃ V W A' δ, V ⊆ U ∧ Tower μ T.toEquiv w V q τ χ W A' ∧
      FlagFormula μ T.toEquiv A' q χ δ ∧
      (∀ i, i < q → δ (i+1) - δ i ≤ (rank {idx i} : ℝ)) ∧
      ∀ i, i < q → ∀ u, max β (τ (i+1)) < u → u < χ (i+1) →
        SubordinateAt μ T.toEquiv W (A' (i+1)) u ∧
        ∀ᵐ x ∂μ, AtomDisk T.toEquiv W (A' (i+1)) u
          (EuclideanSpace ℝ (Fin (rank (Finset.Iic (idx i))))) x := by
  have hflag := R.delayed_flag ht hk hK P F hu hs hball hT H (half_pos hs₀)
  have hi' : ∃ M : ℝ, 0 < M ∧ ∀ x y, dist (T.symm x) (T.symm y) ≤ M * dist x y :=
    ⟨max 1 (N:ℝ), zero_lt_one.trans_le (le_max_left _ _), fun x y =>
      (hi.dist_le_mul x y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)⟩
  obtain ⟨V,W,A',hsub,hW,δ,hδ,hr⟩ := hflag.formula ht hi.continuous hi' hw hbr hd
    (half_lt_self hs₀) R.set R.full H.count (H.last.trans hs₀) hmesh
  refine ⟨V,W,A',δ,hsub,hW,hδ,fun i hi => by simpa only [levelRank_succ] using hr i hi, ?_⟩
  exact R.disks_of_tower ht hk hK P F hu hs hball hi.continuous H.toPositiveCuts hβ hc hW

end RegularSplitting
end LedrappierYoung
