import LedrappierYoung.RiemannianFormula

/-!
# Transferring the disk formula to the manifold

The tangent spaces at a regular point are characterized by the forward
and backward growth of nonzero vectors. The proof uses that same splitting
for the disk ranks, the entropy increments and the equality criterion.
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
    {a : Choice d X} {U : Set X} {lam : Fin k → ℝ}
    {E : Fin k → X → Submodule ℝ V(d)} {rank : Finset (Fin k) → ℕ}

omit [BorelSpace X] [CompactSpace X] [IsProbabilityMeasure μ] in
theorem RegularSplitting.tangent_spectrum (R : RegularSplitting μ T (gen a T) U k lam E rank)
    (hT : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm) :
    TangentSpectrum μ T U lam (fun x i => tangentBand a x (E i x)) :=
  ⟨R.set, R.full, R.inv, R.strict, R.tangent_rates hT hi, R.tangent_equiv,
    fun x hx y hy S => (R.tangent_rank x hx S).trans (R.tangent_rank y hy S).symm⟩

/-- The tangent statement only needs the local geometry at positive
rates. It applies to either sign of the terminal cutoff. -/
theorem RegularSplitting.tangent_flag_at {last : ℝ → Prop}
    (R : RegularSplitting μ T (gen a T) U k lam E rank)
    {I : Type} [MeasurableSpace I] {w : X → I} (hi : Continuous T.symm)
    (H : DiskFormulaAt last μ T.toEquiv U lam E rank w) :
    ∃ q L δ, UnstableFlag μ T U lam (fun x i => tangentBand a x (E i x)) q L δ := by
  obtain ⟨q, τ, β, Y, L, δ, hq, hqk, hβ, hcut, _, hm, hY, hs, hy, hn, ho, ht, _, hg,
    hzero, he, hsum, hb⟩ := H
  refine ⟨q, L, δ, hq, hqk.2, hzero, hn, ho, ht, ?_, he, ?_, ?_, hsum, ?_⟩
  · refine ⟨Y, hm, hY, hs, hy, fun j hj => ⟨_, hβ.trans_le (le_max_left _ _),
      (hcut j hj).1, fun v hv hv' => ?_⟩⟩
    filter_upwards [R.full, (hg j hj v hv hv').2] with x hx hd
    rw [R.tangent_rank x hx (Finset.Iic j)]
    exact hd
  · intro j hj
    obtain ⟨b, h, h'⟩ := exists_between (hcut j hj).1
    have hL : FastPartition μ T.toEquiv (lam j) (L (j.val+1)) :=
      ⟨Y, b, hY, hβ.trans (max_lt_iff.mp h).1, h', (hg j hj b h h').1,
        fun v hv hv' => contractsOnAtom_of_disk (hg j hj v (h.trans hv) hv').2⟩
    exact ⟨hL, fun _ hQ => hL.exact hQ hi
      (he.mono fun _ hx => hx _ (Nat.succ_pos j.val) ((hq j).mp hj))⟩
  · intro j hj
    obtain ⟨x, hx⟩ := R.full.exists
    obtain ⟨h, _, h'⟩ := (hb x hx).2.1 j hj
    refine ⟨h, fun y hy => ?_, h'⟩
    rw [rank_tangentBand]
    exact ((hb y hy).2.1 j hj).2.1
  · intro x hx
    dsimp only
    simp_rw [rank_tangentBand]
    let S := Finset.univ.filter (fun j => 0 < lam j)
    rw [R.tangent_rank x hx S, (R.band S).rank x hx |>.symm]
    exact (hb x hx).2.2

theorem RegularSplitting.tangent_flag (R : RegularSplitting μ T (gen a T) U k lam E rank)
    {I : Type} [MeasurableSpace I] {w : X → I} (hi : Continuous T.symm)
    (H : DiskFormula μ T.toEquiv U lam E rank w) :
    ∃ q L δ, UnstableFlag μ T U lam (fun x i => tangentBand a x (E i x)) q L δ :=
  R.tangent_flag_at (last := (· < 0)) hi H

end LedrappierYoung
