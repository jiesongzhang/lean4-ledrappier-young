import LedrappierYoung.RiemannianFormula

/-!
# Unstable disks on a set meeting each fast leaf in one point

The ambient unstable disks can have positive dimension even when every
conditional law is a point mass. Their traces on a common invariant set
are singletons as soon as distinct points of that set never converge
exponentially in the past. This argument allows neutral exponents.
-/

open MeasureTheory ErgodicTheory Bundle Manifold Set Filter Metric
open InvariantGraphs SmoothDynamics.Frame SmoothDynamics.FastLeaves
open scoped Matrix.Norms.L2Operator

namespace LedrappierYoung

open Recurrent

/-- Restrict a contracting disk to a set where its centre is isolated in
the fast leaf. Only the contraction and metric bounds on the disk are used. -/
private theorem singleton_atom_disk {X : Type} [MetricSpace X] [MeasurableSpace X]
    [StandardBorelSpace X] {T : X ≃ X} {Y : Set X} {x : X}
    {S : Type} [NormedAddCommGroup S] {j : S → X} {b t B C : ℝ}
    (hx : x ∈ Y) (h : ∀ y ∈ Y, y ∈ leaf T b x → x = y)
    (hb : b < t) (hB : 0 < B) (hj : j 0 = x)
    (hd : ∀ s, ‖s‖ ≤ 1 → ∀ n : ℕ,
      dist (T.symm^[n] x) (T.symm^[n] (j s)) ≤ B * scale (-t) n)
    (hl : ∀ s, ‖s‖ ≤ 1 → ∀ u, ‖u‖ ≤ 1 → dist s u ≤ C * dist (j s) (j u) ∧
      dist (j s) (j u) ≤ B * dist s u) :
    AtomDisk T Y (Fast.points X) t S x := by
  refine ⟨j, B, max 1 C, 1, hj, hB, lt_max_of_lt_left zero_lt_one, zero_lt_one, hd, ?_, ?_⟩
  · intro s hs u hu
    obtain ⟨h₁, h₂⟩ := hl s hs u hu
    exact ⟨h₁.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg), h₂⟩
  intro y _
  change x = y ↔ _
  constructor
  · rintro rfl
    exact ⟨hx, 0, by simp, hj⟩
  · rintro ⟨hy, s, hs, rfl⟩
    apply h _ hy
    refine mem_iff_exp_bound.mpr ⟨t, hb, B, hB.le, Eventually.of_forall fun n => ?_⟩
    rw [mul_comm (-t)]
    exact hd s hs n

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," X ")" => (fun x : X => TangentSpace I(d) x)

variable {d k : ℕ} {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [ChartedSpace V(d) X] [IsManifold I(d) 1 X] [RiemannianBundle TX(d,X)]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X}
    {a : Choice d X} {O : X → Set X} {B : ℝ} {U : Set X} {lam : Fin k → ℝ}
    {E : Fin k → X → Submodule ℝ V(d)} {rank : Finset (Fin k) → ℕ}

/-- Singleton labels realize the disk condition at every positive exponent.
For each level, choose a cutoff above zero and all slower exponents. -/
theorem RegularSplitting.singleton_disks
    (R : RegularSplitting μ T (gen a T) U k lam E rank)
    (P : MetricPatches a O B) (ht : Ergodic T μ)
    (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    {α : ℝ} (hhi : ChartHolder d T.symm α)
    (h : ∃ Y : Set X, MeasurableSet Y ∧ (∀ᵐ x ∂μ, x ∈ Y) ∧
      (∀ x, T x ∈ Y ↔ x ∈ Y) ∧ ∀ x ∈ Y, ∀ y ∈ Y, ∀ b : ℝ, 0 < b →
        y ∈ leaf T.toEquiv b x → x = y) :
    ∃ Y : Set X, MeasurableSet Y ∧ (∀ᵐ x ∂μ, x ∈ Y) ∧ Y ⊆ U ∧
      (∀ x, T x ∈ Y ↔ x ∈ Y) ∧ ∀ j, 0 < lam j → ∃ b, 0 < b ∧ b < lam j ∧
        ∀ v, b < v → v < lam j → ∀ᵐ x ∂μ, AtomDisk T.toEquiv Y (Fast.points X) v
          (EuclideanSpace ℝ (Fin (Module.finrank ℝ
            (⨆ i ∈ Finset.Iic j, tangentBand a x (E i x) : Submodule ℝ (TangentSpace I(d) x))))) x := by
  obtain ⟨Y, hm, hY, hI, hsing⟩ := h
  obtain ⟨D, p, g, L, M, u, hP, hF, hu, hball⟩ := Atlas.manifold_atlas P hi hhi
  obtain ⟨K, hK⟩ := generator_bound a hf hi
  rw [← inverse_generator a hf hi] at hF
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hk, P', F'⟩ :=
    R.ambient_data hf.continuous hi.continuous hK hP hF hu hball
  have hb (x : X) (_ : x ∈ U) : closedBall x (min u 1) ⊆ D x :=
    (closedBall_subset_closedBall (min_le_left _ _)).trans (hball x)
  refine ⟨Y ∩ U, hm.inter R.set, hY.and R.full, inter_subset_right,
    fun x => and_congr (hI x) (R.inv x), ?_⟩
  intro j hj
  obtain ⟨c, ξ, τ, _, hband, hlow, hhigh⟩ :=
    slower_interval (i := j) (lam := lam) (τ := lam j) fun _ h => R.strict h
  have hslow (l : Fin k) (hl : j < l) : lam l < τ := by
    linarith only [hlow, (hband l (Finset.mem_Ioi.mpr hl)).2]
  obtain ⟨b, hb₀, hb₁⟩ := exists_between (max_lt hj hhigh)
  have hbpos := (max_lt_iff.mp hb₀).1
  refine ⟨b, hbpos, hb₁, ?_⟩
  intro v hv hv'
  obtain ⟨w, hvw, hw⟩ := exists_between hv'
  have hd := R.inclusive_disk ht (le_max_left _ _) hk P' F' (lt_min hu zero_lt_one)
    (min_le_right _ _) hb hi.continuous j hslow (hb₀.trans hv) hvw hw
  filter_upwards [hY, R.full, hd] with x hx hxU hdx
  obtain ⟨f, C, hzero, hdec, hbi, _⟩ := hdx
  rw [R.tangent_rank x hxU (Finset.Iic j)]
  exact singleton_atom_disk ⟨hx, hxU⟩ (fun y hy => hsing x hx y hy.1 b hbpos) hv
    (mul_pos (by norm_num) (zero_lt_one.trans_le P'.size)) hzero hdec hbi

end LedrappierYoung
