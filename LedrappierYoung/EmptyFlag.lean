import LedrappierYoung.RiemannianFormula
import LedrappierYoung.FullContraction
import LedrappierYoung.StableEntropy

/-!
# The empty unstable flag

If all rates are negative, chart contraction and recurrence on pairs
give an atomic measure. In particular the KS entropy is the empty sum.
The proof also covers the zero-dimensional model.
-/

noncomputable section

open MeasureTheory ErgodicTheory ErgodicTheory.Entropy Bundle Manifold Set Filter
open InvariantGraphs InvariantGraphs.LedrappierYoung
open SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open scoped Matrix.Norms.L2Operator Topology

namespace LedrappierYoung

open Recurrent

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," X ")" => (fun x : X => TangentSpace I(d) x)

variable {d k : ℕ} {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [ChartedSpace V(d) X] [IsManifold I(d) 1 X] [RiemannianBundle TX(d,X)]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X}
    {a : Choice d X} {O : X → Set X} {B : ℝ} {U : Set X} {lam : Fin k → ℝ}
    {E : Fin k → X → Submodule ℝ V(d)} {rank : Finset (Fin k) → ℕ}

theorem RegularSplitting.negative_atomic
    (R : RegularSplitting μ T (gen a T) U k lam E rank)
    (P : MetricPatches a O B) (ht : Ergodic T μ)
    (hT : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    {α : ℝ} (hh : ChartHolder d T α) (hn : ∀ i, lam i < 0) :
    (∀ᵐ x ∂μ, 0 < μ {x}) ∧ ksEntropy μ T = 0 := by
  obtain ⟨D, p, g, L, M, u, hP, hF, hu, hball⟩ :=
    Atlas.manifold_atlas P (T := T.symm) hT hh
  obtain ⟨K, hK⟩ := generator_bound a hT hi
  have hf : AmbientDerivative univ g
      (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (gen a T x)) M α := by
    simp only [to_gen]
    exact hF
  have hs := R.full_contraction ht hK hP hf hu hball hn
  have ha := ae_atoms_of_stable ht.toMeasurePreserving hs
  exact ⟨ha, ksEntropy_eq_zero_of_ae_atoms ht ha⟩

omit [IsManifold I(d) 1 X] in
theorem TangentSpectrum.empty_flag
    {W : ∀ x : X, Fin k → Submodule ℝ (TangentSpace I(d) x)}
    (S : TangentSpectrum μ T U lam W) (hn : ∀ i, lam i < 0) (hz : ksEntropy μ T = 0) :
    UnstableFlag μ T U lam W 0 (fun _ => Fast.points X) (fun _ => 0) := by
  have h (j) (hj : 0 < lam j) : False := (hn j).not_gt hj
  have he : (Finset.univ.filter (fun j => 0 < lam j)) = ∅ :=
    Finset.eq_empty_of_forall_notMem fun j hj => h j (Finset.mem_filter.mp hj).2
  refine ⟨fun j => iff_of_false (h j) (Nat.not_lt_zero _), Nat.zero_le _, rfl,
    fun i hi => (Nat.not_lt_zero i hi).elim, ?_, ?_, ?_, ?_,
    fun j hj => (h j hj).elim, fun j hj => (h j hj).elim, ?_, ?_⟩
  · intro i hi hi'
    omega
  · simp [flagEntropy, dimProfile, hz]
  · exact ⟨U, S.regular, S.full, Subset.rfl, S.invariant, fun j hj => (h j hj).elim⟩
  · exact ae_of_all _ fun _ i hi hi' => by omega
  · simp [he, hz]
  · intro x _
    dsimp only
    rw [he]
    have hbot : (⨆ j ∈ (∅ : Finset (Fin k)), W x j) = ⊥ :=
      bot_unique (iSup_le fun j => iSup_le fun h => (Finset.notMem_empty j h).elim)
    rw [hbot]
    simp [hz]

end LedrappierYoung
