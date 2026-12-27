import LedrappierYoung.AmbientFormula
import LedrappierYoung.DiskFlag

/-!
# Entropy and exact dimension on locally parametrized atoms

The same increasing partitions realize all the entropy increments,
the dimension identities and both local inclusions. The disk at a
typical centre meets the common regular set locally in exactly the atom.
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

open SmoothDynamics.FastLeaves SmoothDynamics.Subordinate

variable [IsProbabilityMeasure μ] [CompactSpace X] [BorelSpace X]
    {I : Type} [MeasurableSpace I]

/-- At every exponent, the admissible disk rates form a nonempty interval.
The dimension of the parameter space is the rank of the whole fast sum
through that exponent. The disk and its local radius can depend on the
chosen rate and base point. The predicate `last` records any available
information on the terminal cutoff. -/
def DiskFormulaAt (last : ℝ → Prop) (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ X)
    (U : Set X) (lam : Fin k → ℝ)
    (E : Fin k → X → Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (rank : Finset (Fin k) → ℕ) (w : X → I) : Prop :=
  ∃ (q : ℕ) (τ : ℕ → ℝ) (β : ℝ) (W : Set X) (L : ℕ → Label X) (δ : ℕ → ℝ),
      (∀ j, 0 < lam j ↔ j.val < q) ∧ (last (τ q) ∧ q ≤ k) ∧ 0 < β ∧
      (∀ j, 0 < lam j → max β (τ (j.val+1)) < lam j ∧ ∀ l > j, lam l < τ (j.val+1)) ∧
      Measurable w ∧ MeasurableSet W ∧ (∀ᵐ x ∂μ, x ∈ W) ∧ W ⊆ U ∧
      (∀ x, T x ∈ W ↔ x ∈ W) ∧ (∀ i, i < q → (L (i+1)).alg ≤ (L i).alg) ∧
      (∀ i, 1 ≤ i → i ≤ q → ObservationData μ T (L i) (flagEntropy μ T L i)) ∧
      (flagEntropy μ T L q : EReal) = ksEntropy μ T ∧
      (∀ i, 1 ≤ i → i ≤ q → ∀ x ∈ W, ∀ y ∈ W,
        (L i).l x = (L i).l y ↔ past T w x = past T w y ∧ y ∈ leaf T (τ i) x) ∧
      (∀ j, 0 < lam j → ∀ v, max β (τ (j.val+1)) < v → v < lam j →
        SubordinateAt μ T W (L (j.val+1)) v ∧
        ∀ᵐ x ∂μ, AtomDisk T W (L (j.val+1)) v
          (EuclideanSpace ℝ (Fin (rank (Finset.Iic j)))) x) ∧
      δ 0 = 0 ∧ (∀ᵐ x ∂μ, ∀ i, 1 ≤ i → i ≤ q → Exact ((L i).law μ x) (δ i)) ∧
      ksEntropy μ T = ((∑ j : Fin k with 0 < lam j,
        lam j * (δ (j.val+1) - δ j.val) : ℝ) : EReal) ∧
      ∀ x ∈ U,
        (∀ j, rank (Finset.Iic j) = Module.finrank ℝ
          (⨆ i ∈ Finset.Iic j, E i x : Submodule ℝ (EuclideanSpace ℝ (Fin d)))) ∧
        (∀ j, 0 < lam j → 0 ≤ δ (j.val+1) - δ j.val ∧
          δ (j.val+1) - δ j.val ≤ Module.finrank ℝ (E j x) ∧
          flagEntropy μ T L (j.val+1) - flagEntropy μ T L j.val =
            lam j * (δ (j.val+1) - δ j.val)) ∧
        let S := Finset.univ.filter (fun j => 0 < lam j)
        let bound := ∑ j ∈ S, lam j * Module.finrank ℝ (E j x)
        ksEntropy μ T ≤ (bound : EReal) ∧
        (ksEntropy μ T = (bound : EReal) ↔ δ q =
          Module.finrank ℝ (⨆ j ∈ S, E j x : Submodule ℝ (EuclideanSpace ℝ (Fin d))))

/-- The hyperbolic version records a strictly negative terminal cutoff. -/
abbrev DiskFormula (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ X)
    (U : Set X) (lam : Fin k → ℝ)
    (E : Fin k → X → Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (rank : Finset (Fin k) → ℕ) (w : X → I) : Prop :=
  DiskFormulaAt (· < 0) μ T U lam E rank w

namespace RegularSplitting

variable (R : RegularSplitting μ T A U k lam E rank)

include R in
/-- Transfer a tower and its local disks to the positive spectral indices.
The flag supplies its own entropy endpoint for either sign of the cutoff. -/
theorem disk_formula_of_tower {ℓ β : ℝ} {w : X → I} {V W : Set X}
    {A' : ℕ → Label X} {δ : ℕ → ℝ} {last : ℝ → Prop}
    (H : PositiveCuts lam q τ χ t idx ℓ) (hlast : last (τ q)) (hβ : 0 < β)
    (hw : Measurable w) (hsmall : ∀ i, i < q → β < χ (i+1)) (hV : V ⊆ U)
    (hL : Tower μ T.toEquiv w V q τ χ W A') (hδ : FlagFormula μ T.toEquiv A' q χ δ)
    (hr : ∀ i, i < q → δ (i+1) - δ i ≤ (rank {idx i} : ℝ))
    (hdisc : ∀ i, i < q → ∀ u, max β (τ (i+1)) < u → u < χ (i+1) →
      SubordinateAt μ T.toEquiv W (A' (i+1)) u ∧
      ∀ᵐ x ∂μ, AtomDisk T.toEquiv W (A' (i+1)) u
        (EuclideanSpace ℝ (Fin (rank (Finset.Iic (idx i))))) x) :
    DiskFormulaAt last μ T.toEquiv U lam E rank w := by
  have hr' : ∀ i, i < q → δ (i+1) - δ i ≤ (levelRank rank idx (i+1) : ℝ) :=
    fun i hi => by simpa only [levelRank_succ] using hr i hi
  have hR := entropy_bound_of_flag hδ hr' fun i hi => (max_lt_iff.mp (H.gap i hi)).1
  simp only [levelRank_succ] at hR
  have hsum := H.sum_positive (g := fun i => χ (i+1) * (δ (i+1) - δ i))
    (h := fun j => lam j * (δ (j.val+1) - δ j.val))
    (fun i hi => by rw [H.indices i hi, H.rates i hi])
  have hbound := H.sum_positive (g := fun i => χ (i+1) * (rank {idx i} : ℝ))
    (h := fun j => lam j * (rank {j} : ℝ)) (fun i hi => by rw [H.rates i hi])
  have hdim := H.sum_positive (g := fun i => (rank {idx i} : ℝ))
    (h := fun j => (rank {j} : ℝ)) (fun _ _ => rfl)
  have hqk : q ≤ k := by
    by_contra! hk
    exact (idx k).isLt.ne (H.indices k hk)
  refine ⟨q, τ, β, W, A', δ, H.positives, ⟨hlast, hqk⟩, hβ, ?_, hw, hL.measurable,
    hL.full, hL.subset.trans hV, hL.invariant, hL.nested, hδ.observations,
    hδ.endpoint, ?_, ?_, hδ.zero, hδ.exact, ?_, ?_⟩
  · intro j hj
    have h := (H.positives j).mp hj
    have hidx : idx j.val = j := Fin.ext (H.indices _ h)
    have h₁ := max_lt (hsmall _ h) (max_lt_iff.mp (H.gap _ h)).2
    have h₂ := H.slower _ h
    rw [H.rates _ h, hidx] at h₁
    rw [hidx] at h₂
    exact ⟨h₁, h₂⟩
  · intro i hi hiq x hx y hy
    rw [hL.on_core i hiq x hx y hy, relation, ite_eq_right (by omega : i ≠ 0)]
  · intro j hj
    have h := (H.positives j).mp hj
    have hidx : idx j.val = j := Fin.ext (H.indices _ h)
    have h' := hdisc _ h
    rw [H.rates _ h, hidx] at h'
    exact h'
  · rw [hδ.total, hsum]
  intro x hx
  refine ⟨fun j => ((R.band (Finset.Iic j)).rank x hx).symm, ?_, ?_⟩
  · intro j hj
    have h := (H.positives j).mp hj
    have hidx : idx j.val = j := Fin.ext (H.indices _ h)
    have h₁ := hr _ h
    have h₂ := hδ.step _ h
    rw [hidx, R.singleton_rank hx] at h₁
    rw [H.rates _ h, hidx] at h₂
    exact ⟨hδ.nonneg _ h, h₁, h₂⟩
  · dsimp only at hR ⊢
    rw [hbound, hdim] at hR
    rw [R.dimension_sum hx, Nat.cast_sum]
    simp_rw [← R.singleton_rank hx]
    exact hR

include R in
theorem disk_formula [StandardBorelSpace I] [Countable I]
    {L N : ℝ≥0} (ht : Ergodic T μ)
    (hk : 1 ≤ K) (hK : ∀ x ∈ U, ‖A x‖ ≤ K ∧ ‖(A x)⁻¹‖ ≤ K)
    (P : AmbientCharts T.toEquiv U D p f B)
    (F : AmbientDerivative U f (fun x => mat (backwardGen A T x)) M α)
    (hu : 0 < u) (hs : u ≤ 1) (hball : ∀ x ∈ U, closedBall x u ⊆ D x)
    (hT : LipschitzWith L T) (hi : LipschitzWith N T.symm) (hmesh : HasMesh X)
    (H : SpectralCuts lam q τ χ t idx (Real.log (max 1 (L:ℝ))))
    {β s : ℝ} (hβ : 0 < β)
    {w : X → I} (hw : Measurable w) (hbr : BoundedBranches T.toEquiv w)
    (hc : ClearPast μ T.toEquiv w univ β) (hs₀ : 0 < s) (hd : PastDecay μ T.toEquiv w s)
    (hsmall : ∀ i, i < q → β < χ (i+1)) :
    DiskFormula μ T.toEquiv U lam E rank w := by
  obtain ⟨V, W, A', δ, hV, hL, hδ, hr, hdisc⟩ :=
    R.disk_flag ht hk hK P F hu hs hball hT hi hmesh H hβ hw hbr hc hs₀ hd
  exact R.disk_formula_of_tower (last := (· < 0)) H.toPositiveCuts H.last hβ hw hsmall hV hL hδ
    hr hdisc

end RegularSplitting
end LedrappierYoung
