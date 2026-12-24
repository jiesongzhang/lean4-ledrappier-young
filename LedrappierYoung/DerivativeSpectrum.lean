import LedrappierYoung.ManifoldAtlas
import LedrappierYoung.TangentRates
import LedrappierYoung.SubordinateFormula

/-!
# The manifold cocycle and its spectrum

Use a single frame at each intermediate point in the chain rule. This
identifies the generator of the inverse dynamics even across different
pieces of the finite covering.
-/

noncomputable section

open MeasureTheory ErgodicTheory ErgodicTheory.Entropy Bundle Manifold Set Filter
open InvariantGraphs InvariantGraphs.LedrappierYoung
open SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open scoped Matrix.Norms.L2Operator Topology

namespace LedrappierYoung

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," X ")" => (fun x : X => TangentSpace I(d) x)

variable {d k : ℕ} {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [ChartedSpace V(d) X] [IsManifold I(d) 1 X] [RiemannianBundle TX(d,X)]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X}
    {a : Choice d X} {O : X → Set X} {B : ℝ} {U : Set X} {lam : Fin k → ℝ}
    {E : Fin k → X → Submodule ℝ V(d)} {rank : Finset (Fin k) → ℕ}

local notation "clm" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)

omit [BorelSpace X] [CompactSpace X] in
theorem inverse_matrix (a : Choice d X) (hT : ContMDiff I(d) I(d) 1 T)
    (hi : ContMDiff I(d) I(d) 1 T.symm) (x : X) :
    (gen a T x)⁻¹ = gen a T.symm (T x) :=
  gen_inv a T.toEquiv hT hi x

theorem generator_bound (a : Choice d X) (hT : ContMDiff I(d) I(d) 1 T)
    (hi : ContMDiff I(d) I(d) 1 T.symm) :
    ∃ K : ℝ, ∀ x, ‖gen a T x‖ ≤ K ∧ ‖(gen a T x)⁻¹‖ ≤ K := by
  obtain ⟨_, C, _, hC⟩ := mat_spec a a hT
  obtain ⟨_, D, _, hD⟩ := mat_spec a a hi
  refine ⟨max C D, fun x => ?_⟩
  rw [inverse_matrix a hT hi, ← Matrix.l2_opNorm_toEuclideanCLM,
    ← Matrix.l2_opNorm_toEuclideanCLM, to_gen, to_gen]
  exact ⟨(hC x).trans (le_max_left _ _), (hD _).trans (le_max_right _ _)⟩

omit [BorelSpace X] [CompactSpace X] in
theorem inverse_generator (a : Choice d X) (hT : ContMDiff I(d) I(d) 1 T)
    (hi : ContMDiff I(d) I(d) 1 T.symm) :
    (fun x => clm (backwardGen (gen a T) T x)) = mat a a T.symm := by
  funext x
  unfold backwardGen
  rw [inverse_matrix a hT hi, to_gen]
  rw [T.apply_symm_apply]

theorem derivative_splitting (a : Choice d X) (ht : Ergodic T μ)
    (hT : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm) :
    ∃ k lam E rank U, RegularSplitting μ T (gen a T) U k lam E rank := by
  obtain ⟨ha, hm, hf, hb⟩ := gen_spec a T.toEquiv hT hi measurable_id μ
  exact regular_splitting ht (gen a T) ha hm hf hb

theorem RegularSplitting.manifold_disks
    (R : RegularSplitting μ T (gen a T) U k lam E rank)
    (P : MetricPatches a O B) (ht : Ergodic T μ)
    (hT : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    {α : ℝ} (hh : ChartHolder d T.symm α)
    (hp : ∃ i, 0 < lam i) (hn : ∀ i, lam i ≠ 0) :
    ∃ (m : ℕ) (w : X → ℕ × (Fin m → ℤ)), DiskFormula μ T.toEquiv U lam E rank w := by
  obtain ⟨D, p, g, L, M, u, hP, hF, hu, hball⟩ := Atlas.manifold_atlas P hi hh
  obtain ⟨K, hK⟩ := generator_bound a hT hi
  rw [← inverse_generator a hT hi] at hF
  exact R.subordinate_entropy_dimension ht hT.continuous hi.continuous hK hP hF hu hball hp hn

end LedrappierYoung
