import LedrappierYoung.ObservedFlag
import LedrappierYoung.NeutralFormula

/-!
# Entropy and conditional dimensions with no spectral restriction

The atoms are specified by a single countable past and exponential
backward convergence. The conditional laws here are for these labels.
In particular no local interior of a past fibre is assumed.
-/

noncomputable section

open MeasureTheory ErgodicTheory ErgodicTheory.Entropy Bundle Manifold Set Filter
open InvariantGraphs InvariantGraphs.LedrappierYoung
open SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open scoped Matrix.Norms.L2Operator Topology

namespace LedrappierYoung

open Recurrent SmoothDynamics.FastLeaves SmoothDynamics.Subordinate

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," X ")" => (fun x : X => TangentSpace I(d) x)

variable {d k : ℕ} {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [ChartedSpace V(d) X] [IsManifold I(d) 1 X] [RiemannianBundle TX(d,X)]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X}
    {a : Choice d X} {O : X → Set X} {B : ℝ} {U : Set X} {lam : Fin k → ℝ}
    {E : Fin k → X → Submodule ℝ V(d)} {rank : Finset (Fin k) → ℕ}

/-- Each positive level uses the same observation, restricted to that
level's fast set. Every point of a typical atom converges backwards
at every strictly smaller rate. -/
structure ObservedUnstableFlag (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X)
    (U : Set X) (lam : Fin k → ℝ) (W : ∀ x : X, Fin k → Submodule ℝ (TangentSpace I(d) x))
    (q : ℕ) (L : ℕ → Label X) (δ : ℕ → ℝ) : Prop where
  positive : ∀ j, 0 < lam j ↔ j.val < q
  length : q ≤ k
  zero : δ 0 = 0
  nested : ∀ i, i < q → (L (i+1)).alg ≤ (L i).alg
  observations : ∀ i, 1 ≤ i → i ≤ q → ObservationData μ T (L i) (flagEntropy μ T.toEquiv L i)
  endpoint : (flagEntropy μ T.toEquiv L q : EReal) = ksEntropy μ T
  codes : ∃ (m : ℕ) (w : X → ℕ × (Fin m → ℤ)) (Y : Set X) (τ : ℕ → ℝ),
    Measurable w ∧ BoundedBranches T.toEquiv w ∧ MeasurableSet Y ∧
    (∀ᵐ x ∂μ, x ∈ Y) ∧ Y ⊆ U ∧ (∀ x, T x ∈ Y ↔ x ∈ Y) ∧
    ∀ j, 0 < lam j → τ (j.val+1) < lam j ∧ (∀ l > j, lam l < τ (j.val+1)) ∧
      Codes T.toEquiv w (τ (j.val+1)) Y (L (j.val+1))
  fast : ∀ j, 0 < lam j → ∀ s, s < lam j → ∀ᵐ x ∂μ, ∀ y,
    (L (j.val+1)).l x = (L (j.val+1)).l y → y ∈ leaf T.toEquiv s x
  exact : ∀ᵐ x ∂μ, ∀ i, 1 ≤ i → i ≤ q → Exact ((L i).law μ x) (δ i)
  step : ∀ j, 0 < lam j →
    0 ≤ δ (j.val+1) - δ j.val ∧
    (∀ x ∈ U, δ (j.val+1) - δ j.val ≤ Module.finrank ℝ (W x j)) ∧
    flagEntropy μ T.toEquiv L (j.val+1) - flagEntropy μ T.toEquiv L j.val =
      lam j * (δ (j.val+1) - δ j.val)
  total : ksEntropy μ T =
    ((∑ j : Fin k with 0 < lam j, lam j * (δ (j.val+1) - δ j.val) : ℝ) : EReal)
  ruelle : ∀ x ∈ U,
    let S := Finset.univ.filter (fun j => 0 < lam j)
    let bound := ∑ j ∈ S, lam j * Module.finrank ℝ (W x j)
    ksEntropy μ T ≤ (bound : EReal) ∧
    (ksEntropy μ T = (bound : EReal) ↔ δ q =
      Module.finrank ℝ (⨆ j ∈ S, W x j : Submodule ℝ (TangentSpace I(d) x)))

/-- Both the tangent spectrum and the observed flag are outputs. -/
def ObservedFormula (d : ℕ) {X : Type} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [CompactSpace X] [ChartedSpace V(d) X] [IsManifold I(d) 1 X]
    [RiemannianBundle TX(d,X)] (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X) : Prop :=
  ∃ (k : ℕ) (lam : Fin k → ℝ) (U : Set X)
    (W : ∀ x : X, Fin k → Submodule ℝ (TangentSpace I(d) x))
    (q : ℕ) (L : ℕ → Label X) (δ : ℕ → ℝ),
    TangentSpectrum μ T U lam W ∧ ObservedUnstableFlag μ T U lam W q L δ

/-- Keep the tower and its labels fixed so that disk estimates for
those very atoms can be added to the measured conclusion. -/
theorem RegularSplitting.observed_of_tower
    (R : RegularSplitting μ T (gen a T) U k lam E rank)
    (ht : Ergodic T μ) {q m : ℕ} {τ χ t : ℕ → ℝ} {idx : ℕ → Fin k} {ℓ : ℝ}
    {w : X → ℕ × (Fin m → ℤ)} {V Y : Set X} {A' : ℕ → Label X} {δ : ℕ → ℝ}
    (H : PositiveCuts lam q τ χ t idx ℓ) (hw : Measurable w)
    (hbr : BoundedBranches T.toEquiv w) (hV : V ⊆ U)
    (hL : Tower μ T.toEquiv w V q τ χ Y A') (hδ : FlagFormula μ T.toEquiv A' q χ δ)
    (hr : ∀ i, i < q → δ (i+1) - δ i ≤ (rank {idx i} : ℝ)) :
    ObservedUnstableFlag μ T U lam (fun x i => tangentBand a x (E i x)) q A' δ := by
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
  refine ⟨H.positives, hqk, hδ.zero, hL.nested, hδ.observations,
    hδ.endpoint, ?_, ?_, hδ.exact, ?_, ?_, ?_⟩
  · refine ⟨m, w, Y, τ, hw, hbr, hL.measurable, hL.full, hL.subset.trans hV, hL.invariant, ?_⟩
    intro j hj
    have h := (H.positives j).mp hj
    have hidx : idx j.val = j := Fin.ext (H.indices _ h)
    have h₁ := (max_lt_iff.mp (H.gap _ h)).2
    have h₂ := H.slower _ h
    rw [H.rates _ h, hidx] at h₁
    rw [hidx] at h₂
    exact ⟨h₁, h₂, hL.codes _ (Nat.succ_pos _) h⟩
  · intro j hj s hs
    have h := (H.positives j).mp hj
    have hidx : idx j.val = j := Fin.ext (H.indices _ h)
    have hs' : s < χ (j.val+1) := by rwa [H.rates _ h, hidx]
    exact (hL.codes _ (Nat.succ_pos _) h).fast (Ergodic.symm (e := T) ht) hL.invariant
      hL.subset (hL.data.blocks _ (Nat.succ_pos _) h) (H.gap _ h) hs'
  · intro j hj
    have h := (H.positives j).mp hj
    have hidx : idx j.val = j := Fin.ext (H.indices _ h)
    have h₁ := hr _ h
    have h₂ := hδ.step _ h
    rw [hidx] at h₁
    rw [H.rates _ h, hidx] at h₂
    refine ⟨hδ.nonneg _ h, fun x hx => ?_, h₂⟩
    rw [rank_tangentBand, ← R.singleton_rank hx]
    exact h₁
  · rw [← hsum]
    exact hδ.total
  · intro x hx
    dsimp only at hR ⊢
    rw [hbound, hdim] at hR
    simp_rw [rank_tangentBand]
    let S := Finset.univ.filter (fun j => 0 < lam j)
    rw [R.tangent_rank x hx S, ← (R.band S).rank x hx, R.dimension_sum hx S, Nat.cast_sum]
    simp_rw [← R.singleton_rank hx]
    exact hR

theorem RegularSplitting.observed_tangent_flag
    (R : RegularSplitting μ T (gen a T) U k lam E rank)
    (ht : Ergodic T μ) (G : ObservedFlag μ T.toEquiv U lam rank) :
    ∃ q L δ, ObservedUnstableFlag μ T U lam (fun x i => tangentBand a x (E i x)) q L δ := by
  obtain ⟨q, τ, χ, t, idx, _, H, m, w, V, Y, A', δ, hw, hbr, hV, hL, hδ, hr⟩ := G
  exact ⟨q, A', δ, R.observed_of_tower ht H hw hbr hV hL hδ hr⟩

theorem RegularSplitting.observed_manifold
    (R : RegularSplitting μ T (gen a T) U k lam E rank)
    (P : MetricPatches a O B) (ht : Ergodic T μ)
    (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    {α : ℝ} (hh : ChartHolder d T α) :
    ∃ q L δ, ObservedUnstableFlag μ T U lam (fun x i => tangentBand a x (E i x)) q L δ := by
  have hg := hh.inverse hf hi
  by_cases hp : ∃ i, 0 < lam i
  · obtain ⟨D, p, g, L, M, u, hP, hF, hu, hball⟩ := Atlas.manifold_atlas P hi hg
    obtain ⟨K, hK⟩ := generator_bound a hf hi
    rw [← inverse_generator a hf hi] at hF
    exact R.observed_tangent_flag ht
      (R.observed_flag ht hf.continuous hi.continuous hK hP hF hu hball hp)
  have hz := R.nonpositive_entropy P ht hf hi hh (fun i => le_of_not_gt (fun h => hp ⟨i, h⟩))
  obtain ⟨q, H⟩ := R.zero_flag P ht hf hi hg hz
  refine ⟨q, _, _, H.positive, H.length, H.zero, H.nested, H.observations, H.endpoint,
    ?_, fun j hj => (hp ⟨j, hj⟩).elim, H.exact, H.step, H.total, H.ruelle⟩
  let w : X → ℕ × (Fin 0 → ℤ) := fun _ => (0, 0)
  have hb : BoundedBranches T.toEquiv w := by
    refine ⟨1, fun _ => ⟨{(0, 0)}, by simp, fun _ _ => ?_⟩⟩
    exact Finset.mem_singleton_self _
  exact ⟨0, w, U, fun _ => 0, measurable_const, hb, R.set, R.full, Subset.rfl,
    R.inv, fun j hj => (hp ⟨j, hj⟩).elim⟩

end LedrappierYoung
