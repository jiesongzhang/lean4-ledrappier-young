import LedrappierYoung.BinaryExample
import LedrappierYoung.GeometricFlag

/-!
# Exact dimension at both levels of the two-speed binary example

The fast plaques are built by the tube construction. A single real
coordinate for the slow future gives the missing transverse comparison.
The invariant joining may have arbitrary dependence between the factors.
-/

open MeasureTheory Filter InvariantGraphs InvariantGraphs.ShiftModel
open InvariantGraphs.Nonuniform InvariantGraphs.LedrappierYoung

namespace LedrappierYoung.Fast.ShiftExample

attribute [local instance] PiNat.metricSpace

noncomputable def exponents (i : ℕ) : ℝ := if i = 1 then Real.log 4 else Real.log 2

variable {A : Type} [TopologicalSpace A] [DiscreteTopology A] [Fintype A]
    [MeasurableSpace A] [BorelSpace A] [StandardBorelSpace A]
    {μ : Measure (Space A × Space Bool)} [IsProbabilityMeasure μ]
    {k : ℕ} {a : Space A × Space Bool → Fin k → Bool} {L : ℕ → Label (Space A × Space Bool)}

omit [Fintype A] [MeasurableSpace A] [BorelSpace A] [StandardBorelSpace A] in
private theorem ultra_stream : IsUltrametricDist (Stream A) :=
  ⟨PiNat.dist_triangle_nonarch⟩

omit [StandardBorelSpace A] in
theorem binary_mesh : HasMesh (Space A × Space Bool) := by
  let _ : IsUltrametricDist (Stream A) := ultra_stream
  let _ : IsUltrametricDist (Stream Bool) := ultra_stream
  let _ : IsUltrametricDist (Space A) := HasMesh.ultra_prod
  let _ : IsUltrametricDist (Space Bool) := HasMesh.ultra_prod
  let _ : IsUltrametricDist (Space A × Space Bool) := HasMesh.ultra_prod
  exact HasMesh.of_ultra

/-- Any tower constructed with the indicated scales realizes the entire
two-level formula and the binary transverse dimension is at most one. -/
theorem binary_formula (ht : Ergodic (system A Bool) μ)
    (H : Tower μ (system A Bool) (1/32) (1/32) rates 2 a L) :
    ∃ δ : ℕ → ℝ, FlagFormula μ (system A Bool) L 2 exponents δ ∧ δ 2 - δ 1 ≤ 1 := by
  have hω : Modulus (fun _ => 0) :=
    ⟨fun _ _ => le_rfl, fun _ _ _ _ _ => le_rfl, tendsto_const_nhds⟩
  have hf : ∀ᵐ x ∂μ, PairRatio (system A Bool) (Tube (system A Bool) (rates 1) (1/32))
      (fun _ => Real.log 4) (fun _ => 0) x := by
    filter_upwards with x
    intro y hy hne
    rw [log_ratio hne hy, sub_self, abs_zero]
  have hc (i : ℕ) (_ : 1 ≤ i) (_ : i ≤ 2) : 0 < exponents i := by
    unfold exponents
    split <;> exact Real.log_pos (by norm_num)
  have hs (i : ℕ) (hi : 1 ≤ i) (hi' : i < 2) :
      Shrinks μ (system A Bool) (L (i+1)) (exponents (i+1)) := by
    have : i = 1 := by omega
    subst i
    apply H.shrinks_of_cutoff (by decide) le_rfl
    change (1 : ℝ) / 2 ≤ Real.exp (-Real.log 2)
    rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have hb (i : ℕ) (hi : 1 ≤ i) (hi' : i < 2) :
      AdaptedBound μ (system A Bool) (L (i+1)) (L i) 1 (exponents (i+1)) := by
    have : i = 1 := by omega
    subst i
    exact binary_adapted H
  obtain ⟨δ, hh, hbound⟩ := H.formula_of_adapted ht (full A Bool)
    (integrable_const (Real.log 4)) hω hf hc (by simp [exponents]) binary_mesh
    (rank := fun _ => 1) hs hb
  exact ⟨δ, hh, by simpa using hbound 1 le_rfl (by decide)⟩

/-- Starting with just an ergodic joining, construct the increasing flag,
its exact conditional dimensions and the individual increment equations. -/
theorem binary_exact (ht : Ergodic (system A Bool) μ) :
    ∃ k : ℕ, ∃ a : Space A × Space Bool → Fin k → Bool, ∃ L : ℕ → Label (Space A × Space Bool),
      Tower μ (system A Bool) (1/32) (1/32) rates 2 a L ∧
      ∃ δ : ℕ → ℝ, FlagFormula μ (system A Bool) L 2 exponents δ ∧
        0 ≤ δ 2 - δ 1 ∧ δ 2 - δ 1 ≤ 1 := by
  obtain ⟨k, a, L, H, _⟩ := exists_tower ht.toMeasurePreserving
  obtain ⟨δ, hh, hb⟩ := binary_formula ht H
  exact ⟨k, a, L, H, δ, hh, hh.nonneg 1 (by decide), hb⟩

end LedrappierYoung.Fast.ShiftExample
