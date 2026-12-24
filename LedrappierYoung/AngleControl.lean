import ErgodicTheory.TwoSided.SplittingAngle
import LedrappierYoung.TemperedRadius

/-!
# Backward angle control for complementary sums of Lyapunov spaces

Both time directions of the splitting theorem apply to the same measurable
family of spaces. On one invariant conull set the logarithmic angle costs
are sublinear for every partial sum. Their two-sided envelopes then give
a common measurable bound for every oblique projection along the past.
-/

open Filter MeasureTheory Set ErgodicTheory SmoothDynamics.PesinBlocks
open scoped Matrix.Norms.L2Operator Topology

namespace LedrappierYoung

variable {X : Type} [MeasurableSpace X] {T : X ≃ᵐ X} {d k : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin d)

/-- A finite family of sublinear costs admits a common measurable prefactor.
The set of centers is fixed before choosing the tolerance. -/
private theorem past_envelope {ι : Type} [Finite ι] {U : Set X} {c : ι → X → ℝ}
    (hm : ∀ i, Measurable (c i))
    (hf : ∀ x ∈ U, ∀ i, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * c i (T^[n] x)) atTop (𝓝 0))
    (hb : ∀ x ∈ U, ∀ i, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * c i (T.symm^[n] x)) atTop (𝓝 0))
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ C : X → ℝ, Measurable C ∧ (∀ x, 1 ≤ C x) ∧
      ∀ x ∈ U, ∀ n : ℕ, ∀ i, Real.exp (c i (T.symm^[n] x)) ≤ C x * scale θ n := by
  let B := fun i => envelope T (c i) θ
  refine ⟨fun x => max 1 (⨆ i, Real.exp (B i x)), measurable_const.max
    (Measurable.iSup fun i => (measurable_envelope T (hm i) θ).exp), fun _ => le_max_left _ _, ?_⟩
  intro x hx n i
  have hr : Regular T (c i) θ x := regular_of_sublinear hθ (hf x hx i) (hb x hx i)
  have h := hr.cost_le (-(n : ℤ))
  rw [orbit_neg_natCast, Int.cast_neg, abs_neg, Int.cast_natCast,
    abs_of_nonneg (Nat.cast_nonneg n), mul_comm θ] at h
  refine (Real.exp_le_exp.mpr h).trans ?_
  rw [Real.exp_add]
  exact mul_le_mul_of_nonneg_right
    ((le_ciSup (finite_range (fun j => Real.exp (B j x))).bddAbove i).trans (le_max_right _ _))
    (scale_pos _ _).le

/-- A nontrivial partial sum makes a positive angle with its complement.
For a zero partial sum the same estimate holds with the convention log 0 = 0. -/
private theorem norm_le_angle {P Q : Submodule ℝ V} (h : Disjoint P Q)
    {v w : V} (hv : v ∈ P) (hw : w ∈ Q) :
    ‖v‖ ≤ Real.exp (-Real.log (sinMinAngle P Q)) * ‖v + w‖ := by
  by_cases hp : P = ⊥
  · rw [hp, Submodule.mem_bot] at hv
    rw [hv, norm_zero]
    exact mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have ha := sinMinAngle_pos hp h
  rw [Real.exp_neg, Real.exp_log ha, le_inv_mul_iff₀ ha, ← sub_neg_eq_add]
  exact sinMinAngle_mul_norm_le hv (Q.neg_mem hw)

/-- All partial projections of a measurable equivariant splitting have
subexponential norm along the backward orbit. The same invariant conull
set works for every tolerance and every subset of the splitting indices. -/
theorem angle_control {μ : Measure X} [IsProbabilityMeasure μ]
    (hT : Ergodic T μ) (A : X → Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ x, (A x).det ≠ 0) (hint : IntegrableLogNorm A μ)
    (hint' : IntegrableLogNorm (fun x => (A x)⁻¹) μ)
    (E : Fin k → X → Submodule ℝ V) (hm : ∀ i, MeasurableSubspace (E i))
    (hsplit : ∀ᵐ x ∂μ, DirectSum.IsInternal (fun i => E i x) ∧
      ∀ i, Submodule.map (Matrix.toEuclideanCLM (𝕜 := ℝ) (A x)).toLinearMap (E i x)
        = E i (T x)) :
    ∃ U : Set X, MeasurableSet U ∧ (∀ᵐ x ∂μ, x ∈ U) ∧ (∀ x, T x ∈ U ↔ x ∈ U) ∧
      ∀ θ > 0, ∃ C : X → ℝ, Measurable C ∧ (∀ x, 1 ≤ C x) ∧
        ∀ x ∈ U, ∀ n : ℕ, ∀ I : Finset (Fin k),
          ∀ v ∈ (⨆ i ∈ I, E i (T.symm^[n] x)), ∀ w ∈ (⨆ i ∈ Iᶜ, E i (T.symm^[n] x)),
            ‖v‖ ≤ C x * scale θ n * ‖v + w‖ := by
  have ht := hT.toMeasurePreserving
  have hi := ht.symm T
  have hinv : ∀ᵐ x ∂μ, DirectSum.IsInternal (fun i => E i x) ∧
      ∀ i, Submodule.map (Matrix.toEuclideanCLM (𝕜 := ℝ) (backwardGen A T x)).toLinearMap
        (E i x) = E i (T.symm x) := by
    filter_upwards [hsplit, hi.quasiMeasurePreserving.ae hsplit] with x hx hy
    refine ⟨hx.1, fun i => ?_⟩
    apply map_of_map_inv (backwardGen_det_ne_zero hA T x)
    have he := hy.2 i
    rw [T.apply_symm_apply] at he
    rw [backwardGen, Matrix.nonsing_inv_nonsing_inv _ (Ne.isUnit (hA _))]
    exact he
  have hf := tendsto_log_sinMinAngle_of_splitting hT A hA hint hint' E hm hsplit
  have hb := tendsto_log_sinMinAngle_of_splitting (Ergodic.symm hT) (backwardGen A T)
    (backwardGen_det_ne_zero hA T) (integrableLogNorm_backwardGen ht hint')
    (integrableLogNorm_backwardGen_inv hA ht hint) E hm hinv
  let c := fun (I : Finset (Fin k)) (x : X) =>
    -Real.log (sinMinAngle (⨆ i ∈ I, E i x) (⨆ j ∈ Iᶜ, E j x))
  have hc (I) : Measurable (c I) :=
    (measurable_log_sinMinAngle (MeasurableSubspace.biSup hm I)
      (MeasurableSubspace.biSup hm Iᶜ)).neg
  have hall : ∀ᵐ x ∂μ, DirectSum.IsInternal (fun i => E i x) ∧
      (∀ I, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * c I (T^[n] x)) atTop (𝓝 0)) ∧
      (∀ I, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * c I (T.symm^[n] x)) atTop (𝓝 0)) := by
    filter_upwards [hsplit, ae_all_iff.mpr hf, ae_all_iff.mpr hb] with x hx h₁ h₂
    refine ⟨hx.1, fun I => ?_, fun I => ?_⟩
    · simpa only [c, mul_neg, neg_zero] using (h₁ I).neg
    · simpa only [c, mul_neg, neg_zero] using (h₂ I).neg
  obtain ⟨G, hG, hg, hgood⟩ := exists_measurable_conull_of_ae _ hall
  obtain ⟨U, hU, hu, hs, he⟩ := invariant_core (T := T.toEquiv) ht hi hG (ae_iff.mpr hg)
  have hback : MapsTo T.symm U U := by
    intro x hx
    apply (he (T.symm x)).mp
    change T (T.symm x) ∈ U
    rwa [T.apply_symm_apply]
  refine ⟨U, hU, hu, he, fun θ hθ => ?_⟩
  obtain ⟨C, hC, h₁, hbound⟩ := past_envelope (T := T) (U := U) hc
    (fun x hx => (hgood x (hs hx)).2.1) (fun x hx => (hgood x (hs hx)).2.2) hθ
  refine ⟨C, hC, h₁, ?_⟩
  intro x hx n I v hv w hw
  have hd := (hgood _ (hs (hback.iterate n hx))).1
  exact (norm_le_angle (disjoint_biSup_biSup_compl hd I) hv hw).trans
    (mul_le_mul_of_nonneg_right (hbound x hx n I) (norm_nonneg _))

end LedrappierYoung
