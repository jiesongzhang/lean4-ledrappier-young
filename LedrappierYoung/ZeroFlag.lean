import LedrappierYoung.ZeroPast
import LedrappierYoung.ZeroDisk
import LedrappierYoung.SingletonFlag
import LedrappierYoung.BothDirections

/-!
# Zero entropy with arbitrary Lyapunov spectrum

All positive layers use the same point label and have dimension zero.
The ranks of the local disks still come from the actual derivative.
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

private theorem positive_length (h : StrictAnti lam) :
    ∃ q : ℕ, (∀ j, 0 < lam j ↔ j.val < q) ∧ q ≤ k := by
  let s := Finset.univ.filter fun j => 0 < lam j
  by_cases hs : s.Nonempty
  · let i := s.max' hs
    refine ⟨i.val + 1, fun j => ?_, i.isLt⟩
    rw [Nat.lt_succ_iff, ← Fin.le_def]
    refine ⟨fun hj => s.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩), ?_⟩
    exact fun hj => lt_of_lt_of_le (Finset.mem_filter.mp (s.max'_mem hs)).2 (h.antitone hj)
  · exact ⟨0, fun j => iff_of_false
      (fun hj => hs ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩) (Nat.not_lt_zero _),
      Nat.zero_le _⟩

/-- An actual unstable flag in the zero entropy case, including all
disk and intrinsic dimension assertions, even in the presence of a centre. -/
theorem RegularSplitting.zero_flag
    (R : RegularSplitting μ T (gen a T) U k lam E rank)
    (P : MetricPatches a O B) (ht : Ergodic T μ)
    (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    {α : ℝ} (hhi : ChartHolder d T.symm α) (hz : ksEntropy μ T = 0) :
    ∃ q, UnstableFlag μ T U lam (fun x i => tangentBand a x (E i x))
      q (fun _ => Fast.points X) (fun _ => 0) := by
  have hs := zero_entropy_fast_singletons (T := T.toEquiv)
    ht.toMeasurePreserving (ht.toMeasurePreserving.symm T) hz
  have hstep := singleton_entropy (T := T.toEquiv) ht.toMeasurePreserving T.symm.measurable
  have hex : ∀ᵐ x ∂μ, Exact ((Fast.points X).law μ x) 0 :=
    SmoothDynamicsErgodic.exact_on_plaques (Fast.points X).meas points_dimension
  obtain ⟨q, hq, hqk⟩ := positive_length R.strict
  refine ⟨q, hq, hqk, rfl, fun _ _ => le_rfl, ?_, ?_, R.singleton_disks P ht hf hi hhi hs,
    hex.mono fun _ hx _ _ _ => hx, ?_, ?_, ?_, ?_⟩
  · intro i _ _
    rw [hstep]
    exact singleton_observation (T := T.toEquiv) ht.toMeasurePreserving T.symm.measurable
  · rw [hstep, hz, EReal.coe_zero]
  · intro j hj
    have hl := singleton_fast hj hs
    exact ⟨hl, fun _ hQ => hl.exact hQ hi.continuous hex⟩
  · intro j _
    simp [hstep]
  · simp [hz]
  · intro x hx
    dsimp only
    let S := Finset.univ.filter fun j => 0 < lam j
    simp_rw [rank_tangentBand]
    rw [R.tangent_rank x hx S, ← (R.band S).rank x hx, R.dimension_sum hx S, Nat.cast_sum, hz]
    simp_rw [← R.singleton_rank hx]
    have hp (i) (hi : i ∈ S) : 0 < lam i := (Finset.mem_filter.mp hi).2
    have hn (i) (hi : i ∈ S) : 0 ≤ lam i * (rank {i} : ℝ) :=
      mul_nonneg (hp i hi).le (Nat.cast_nonneg _)
    refine ⟨EReal.coe_nonneg.mpr (Finset.sum_nonneg hn), ?_⟩
    rw [eq_comm, EReal.coe_eq_zero, Finset.sum_eq_zero_iff_of_nonneg hn, eq_comm (a := 0),
      Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Nat.cast_nonneg _)]
    exact forall_congr' fun i => forall_congr' fun hi => mul_eq_zero.trans
      (or_iff_right (hp i hi).ne')

end LedrappierYoung
