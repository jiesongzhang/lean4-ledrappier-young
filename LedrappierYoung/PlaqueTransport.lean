import LedrappierYoung.LeafGeometry

/-!
# Forward transport of smooth plaques

Equivariance of the specified tangent subspaces suffices. The tracking
exponent stays the same since the map commutes with its inverse iterates.
-/

noncomputable section

open Metric Filter MeasureTheory Manifold Bundle Set SmoothDynamics.Frame
open scoped Topology NNReal Matrix.Norms.L2Operator

namespace LedrappierYoung

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," X ")" => (fun x : X => TangentSpace I(d) x)

variable {d m : ℕ} {X : Type} [MetricSpace X] [ChartedSpace V(d) X] [IsManifold I(d) 1 X]
    {W : ∀ x : X, Submodule ℝ (TangentSpace I(d) x)} {x : X}
    {T : X ≃ X} {t : ℝ} {j : V(m) → X} {K N : ℝ≥0}

theorem SmoothPlaque.forward (hj : SmoothPlaque T W x t j) (hf : ContMDiff I(d) I(d) 1 T)
    (hT : LipschitzWith K T) (hi : LipschitzWith N T.symm)
    (he : (W x).map (mfderiv I(d) I(d) T x).toLinearMap = W (T x)) :
    SmoothPlaque T W (T x) t (T ∘ j) := by
  have h0 : (0 : V(m)) ∈ ball (0 : V(m)) 1 := mem_ball_self zero_lt_one
  refine ⟨congrArg T hj.centre, ?_, ?_, ?_⟩
  · intro u hu
    exact ((hf (j u)).comp u (hj.regular.contMDiffAt (isOpen_ball.mem_nhds hu))).contMDiffWithinAt
  · have h' := (hj.regular.contMDiffAt (isOpen_ball.mem_nhds h0)).mdifferentiableAt one_ne_zero
    rw [mfderiv_comp _ ((hf _).mdifferentiableAt one_ne_zero) h']
    change LinearMap.range ((mfderiv I(d) I(d) T (j 0)).toLinearMap.comp
      (mfderiv I(m) I(d) j 0).toLinearMap) = W (T (j 0))
    rw [LinearMap.range_comp, hj.tangent, hj.centre]
    exact he
  · obtain ⟨B, C, hB, hC, hb⟩ := hj.bounds
    have hcomm : Function.Commute T T.symm := fun z =>
      (T.apply_symm_apply z).trans (T.symm_apply_apply z).symm
    refine ⟨(K + 1 : ℝ) * B, C * (N + 1 : ℝ), by positivity, by positivity, ?_⟩
    intro s hs u hu
    obtain ⟨h, h'⟩ := hb s hs u hu
    constructor
    · have hlow := hi.dist_le_mul (T (j s)) (T (j u))
      rw [T.symm_apply_apply, T.symm_apply_apply] at hlow
      rw [mul_assoc]
      exact h.trans (mul_le_mul_of_nonneg_left (hlow.trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right zero_le_one) dist_nonneg)) hC.le)
    · intro n
      simp only [Function.comp_apply, ← hcomm.iterate_right n (j s), ← hcomm.iterate_right n (j u), mul_assoc]
      have hw := hT.dist_le_mul_of_le (h' n)
      rw [mul_assoc B] at hw
      exact hw.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (mul_nonneg hB.le (mul_nonneg (scale_pos _ _).le dist_nonneg)))

theorem SmoothPlaque.forward_iterate (hf : ContMDiff I(d) I(d) 1 T)
    (hT : LipschitzWith K T) (hi : LipschitzWith N T.symm)
    (he : ∀ n : ℕ, let z := T.symm^[n] x;
      (W z).map (mfderiv I(d) I(d) T z).toLinearMap = W (T z)) (n : ℕ)
    (hj : SmoothPlaque T W (T.symm^[n] x) t j) :
    SmoothPlaque T W x t (T^[n] ∘ j) := by
  induction n generalizing j with
  | zero => exact hj
  | succ n ih =>
    have h := hj.forward hf hT hi (he (n+1))
    rw [Function.iterate_succ_apply' T.symm, T.apply_symm_apply] at h
    exact ih h

variable {k : ℕ} [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [RiemannianBundle TX(d,X)]
    {μ : Measure X} [IsProbabilityMeasure μ] {S : X ≃ᵐ X}
    {a : Choice d X} {O : X → Set X} {B : ℝ} {U : Set X} {lam : Fin k → ℝ}
    {E : Fin k → X → Submodule ℝ V(d)} {rank : Finset (Fin k) → ℕ}

omit [IsProbabilityMeasure μ] in
theorem RegularSplitting.lipschitz_both (R : RegularSplitting μ S (gen a S) U k lam E rank)
    (P : MetricPatches a O B) (hf : ContMDiff I(d) I(d) 1 S)
    (hi : ContMDiff I(d) I(d) 1 S.symm) {α : ℝ} (hh : ChartHolder d S.symm α) :
    ∃ L M : ℝ≥0, LipschitzWith L S ∧ LipschitzWith M S.symm := by
  obtain ⟨_, _, _, _, _, _, hP, hF, hu, hball⟩ := Atlas.manifold_atlas P hi hh
  obtain ⟨_, hK⟩ := generator_bound a hf hi
  rw [← inverse_generator a hf hi] at hF
  obtain ⟨L, M, _, _, _, _, hL, hM, _⟩ :=
    R.ambient_data hf.continuous hi.continuous hK hP hF hu hball
  exact ⟨L, M, hL, hM⟩

end LedrappierYoung
