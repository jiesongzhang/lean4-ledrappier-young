import LedrappierYoung.FastDecay
import LedrappierYoung.ObservedFormula
import LedrappierYoung.WeightedMarker
import LedrappierYoung.WeightedSpectral

/-!
# Clearance for the entire positive flag in the presence of a zero rate

Weight chords by the last positive cutoff. Return markers give a fixed
observation with clearance and uniform decay on the intersection with
the last fast set. Smaller grids are used only for the entropy estimate.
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
theorem neutral_observation (ht : Ergodic T μ)
    (hk : 1 ≤ K) (hK : ∀ x ∈ U, ‖A x‖ ≤ K ∧ ‖(A x)⁻¹‖ ≤ K)
    (P : AmbientCharts T.toEquiv U D p f B)
    (F : AmbientDerivative U f (fun x => mat (backwardGen A T x)) M α)
    (hu : 0 < u) (hs : u ≤ 1) (hball : ∀ x ∈ U, closedBall x u ⊆ D x)
    (hT : LipschitzWith L T) (hback : LipschitzWith N T.symm)
    (hπ : LipschitzWith K' π) (hj : AntilipschitzWith J π)
    (H : PositiveCuts lam q τ χ t idx (Real.log (max 1 (L:ℝ)))) (hτ : 0 < τ q) :
    ∃ (w : X → ℕ × (Fin m → ℤ)) (s : ℝ), τ q < s ∧ Measurable w ∧
      BoundedBranches T.toEquiv w ∧ ClearPast μ T.toEquiv w univ (τ q) ∧
      FastDecay μ T.toEquiv w (τ q) s := by
  obtain ⟨i, hi⟩ : ∃ i, i + 1 = q := ⟨q - 1, Nat.sub_add_cancel H.count⟩
  have hi' : i < q := by omega
  have hmid := (max_lt_iff.mp (H.gap i hi')).2
  have hgap := (H.above i hi').trans (H.margin i hi')
  rw [H.rates i hi', hi] at hmid
  rw [H.rates i hi'] at hgap
  have hslow (j : Fin k) (hj : j > idx i) : lam j < τ q / 2 := by
    have hl := Fin.lt_def.mp hj
    rw [H.indices i hi'] at hl
    apply lt_of_le_of_lt _ (half_pos hτ)
    apply le_of_not_gt
    intro hp
    have hj' := (H.positives j).mp hp
    omega
  obtain ⟨Z, r, a, n, hZ, hm, hr, ha, hw⟩ :=
    R.weighted_windows ht hk hK P F hu hs hball (idx i) (hτ.trans hmid)
      (H.faster i hi') hslow hgap (half_lt_self hτ) hτ hmid (half_pos hτ)
  obtain ⟨w, hw', hbr, hc, hd⟩ := hw.observation (Ergodic.symm (e := T) ht) hT hback
    hπ hj hZ hm hr (half_pos hτ) ha (half_lt_self hτ) hτ
  exact ⟨w, τ q + a, lt_add_of_pos_right _ ha, hw', hbr, hc, hd⟩

include R in
/-- All levels use the same observation and the same invariant set. -/
theorem neutral_disk_tower (ht : Ergodic T μ)
    (hk : 1 ≤ K) (hK : ∀ x ∈ U, ‖A x‖ ≤ K ∧ ‖(A x)⁻¹‖ ≤ K)
    (P : AmbientCharts T.toEquiv U D p f B)
    (F : AmbientDerivative U f (fun x => mat (backwardGen A T x)) M α)
    (hu : 0 < u) (hs : u ≤ 1) (hball : ∀ x ∈ U, closedBall x u ⊆ D x)
    (hT : LipschitzWith L T) (hi : LipschitzWith N T.symm)
    (hπ : LipschitzWith K' π) (hj : AntilipschitzWith J π)
    (H : PositiveCuts lam q τ χ t idx (Real.log (max 1 (L:ℝ))))
    (i₀ : Fin k) (hz : lam i₀ = 0) :
    ∃ (w : X → ℕ × (Fin m → ℤ)) (V Y : Set X) (A' : ℕ → Label X) (δ : ℕ → ℝ),
      Measurable w ∧ BoundedBranches T.toEquiv w ∧ V ⊆ U ∧
      Tower μ T.toEquiv w V q τ χ Y A' ∧ FlagFormula μ T.toEquiv A' q χ δ ∧
      (∀ i, i < q → δ (i+1) - δ i ≤ (rank {idx i} : ℝ)) ∧
      ∀ j, 0 < lam j → ∃ b, 0 < b ∧ b < lam j ∧ ∀ v, b < v → v < lam j →
        SubordinateAt μ T.toEquiv Y (A' (j.val+1)) v ∧
        ∀ᵐ x ∂μ, AtomDisk T.toEquiv Y (A' (j.val+1)) v
          (EuclideanSpace ℝ (Fin (rank (Finset.Iic j)))) x := by
  obtain ⟨hβ, s, hgap, hfast⟩ := H.neutral_gap R.strict i₀ hz
  have bands := R.neutral_bands ht hk hK P F hu hs hball i₀ hz (hβ.trans hgap) hfast
  obtain ⟨w, r, hr, hw, hbr, hc, hd⟩ :=
    R.neutral_observation ht hk hK P F hu hs hball hT hi hπ hj H hβ
  have hr₀ := hβ.trans hr
  have hflag := R.delayed_flag_of_positive ht hk hK P F hu hs hball hT H (half_pos hr₀)
  have hi' : ∃ M : ℝ, 0 < M ∧ ∀ x y, dist (T.symm x) (T.symm y) ≤ M * dist x y :=
    ⟨max 1 (N:ℝ), zero_lt_one.trans_le (le_max_left _ _), fun x y =>
      (hi.dist_le_mul x y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)⟩
  obtain ⟨V, hV, G⟩ := hflag.on_fast ht hi.continuous hi' hw hd hβ hr
    (half_lt_self hr₀) R.set R.full
  obtain ⟨Y, A', hW, δ, hδ, hrank⟩ :=
    G.formula_with_bands ht hi.continuous hw hbr H.count hβ hgap hT hπ hj bands
  refine ⟨w, V, Y, A', δ, hw, hbr, hV, hW, hδ,
    fun i hi => by simpa only [levelRank_succ] using hrank i hi, ?_⟩
  intro j hj
  have hiq := (H.positives j).mp hj
  have hid : idx j.val = j := Fin.ext (H.indices _ hiq)
  have hab := (max_lt_iff.mp (H.gap _ hiq)).2
  have hsl := H.slower _ hiq
  rw [H.rates _ hiq, hid] at hab
  rw [hid] at hsl
  have hj₀ : j < i₀ := by
    by_contra! hle
    exact hj.not_ge ((R.strict.antitone hle).trans_eq hz)
  refine ⟨max (τ q) (τ (j.val+1)), hβ.trans_le (le_max_left _ _),
    max_lt (hgap.trans (hfast _ hj₀)) hab, ?_⟩
  intro f₀ hf hf'
  obtain ⟨v, hfv, hv⟩ := exists_between hf'
  have hei : Ergodic T.toEquiv.symm μ := Ergodic.symm (e := T) ht
  have hbc : ClearPast μ T.toEquiv w V f₀ := by
    filter_upwards [hc.mono (max_lt_iff.mp hf).1.le] with x hx
    obtain ⟨r, hr, he⟩ := hx
    exact ⟨r, hr, fun y _ => he y trivial⟩
  have hrates : χ (j.val+1) = lam j := (H.rates _ hiq).trans (congrArg lam hid)
  refine ⟨hW.subordinate hei _ (Nat.succ_pos _) hiq (max_lt_iff.mp hf).2.le
    (hf'.trans_eq hrates.symm) hbc, ?_⟩
  have hD := R.inclusive_disk ht hk hK P F hu hs hball hi.continuous j hsl
    (max_lt (hβ.trans (max_lt_iff.mp hf).1) (max_lt_iff.mp hf).2) hfv hv
  exact hW.atom_disk hei hi.continuous hc hβ _ (Nat.succ_pos _) hiq hf hfv
    (hv.trans_eq hrates.symm) (mul_pos (by norm_num) (zero_lt_one.trans_le P.size)) hD

end RegularSplitting
end LedrappierYoung
