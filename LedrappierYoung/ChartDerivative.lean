import LedrappierYoung.MovingChart
import LedrappierYoung.RateMargins
import LedrappierYoung.SplitDerivative

/-!
# Derivative estimates in moving charts

A spectral gap on either side of the middle exponent leaves room for
both a positive width of the middle band and a uniform derivative error.
The constants are chosen before specifying any charts or block spaces.
-/

open Filter
open scoped Topology

namespace LedrappierYoung.MovingChart

/-- Numerical margins for a middle block with rates in `[χ - δ, χ + δ]`. -/
structure DerivativeMargins (τ a χ b f «λ» ν η g r δ ε : ℝ) : Prop where
  slow_gap : τ < a
  loss_pos : 0 < η
  band_pos : 0 < δ
  error_pos : 0 < ε
  middle_gap : a + η ≤ b - η
  fast_gap : b - η < g
  gain : f + η ≤ g
  weight_gap : g < r
  fast : Real.exp (-«λ») + ε ≤ Real.exp (-r)
  middle : Real.exp (-(χ - δ)) + ε ≤ Real.exp (-(a + η))
  lower : Real.exp (-(b - η)) + ε ≤ Real.exp (-(χ + δ))
  slow : Real.exp (-(τ - η)) + ε ≤ Real.exp (-ν)
  error : Real.exp (b - η) * ε + Real.exp (b - η) * Real.exp (-g) < 1

variable {τ a χ b f «λ» ν η g r δ ε : ℝ}

/-- Reserve half of the original perturbation tolerance for variation
within the middle block. -/
theorem band_rate_margins (hν : ν < τ) (ha : τ < a) (hχ : a < χ)
    (hb : χ < b) (hf : b < f) (hl : f < «λ») :
    ∃ η g r δ ε : ℝ, DerivativeMargins τ a χ b f «λ» ν η g r δ ε := by
  obtain ⟨η, g, r, e, hη, he, hmid, hbg, hfg, hgr, hL, hD, hD', hH, herr⟩ :=
    rate_margins hν ha hχ hb hf hl
  have ht₁ : ContinuousAt (fun d : ℝ => Real.exp (-(χ - d))) 0 := by fun_prop
  have ht₂ : ContinuousAt (fun d : ℝ => Real.exp (-(χ + d))) 0 := by fun_prop
  have h₁ : ∀ᶠ d : ℝ in 𝓝 0, Real.exp (-(χ - d)) < Real.exp (-χ) + e / 2 :=
    ht₁.tendsto.eventually_lt_const (by simp only [sub_zero]; linarith only [he])
  have h₂ : ∀ᶠ d : ℝ in 𝓝 0, Real.exp (-χ) - e / 2 < Real.exp (-(χ + d)) :=
    ht₂.tendsto.eventually_const_lt (by simp only [add_zero]; linarith only [he])
  have hpos : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := eventually_mem_nhdsWithin
  obtain ⟨δ, hδ, hd₁, hd₂⟩ := (hpos.and ((h₁.and h₂).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨η, g, r, δ, e / 2, ha, hη, hδ, half_pos he, hmid, hbg, hfg, hgr, ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [hL, he]
  · linarith only [hd₁, hD]
  · linarith only [hd₂, hD']
  · linarith only [hH, he]
  · linarith only [herr, mul_pos (Real.exp_pos (b - η)) he]

section

variable {X S W U : Type} [NormedAddCommGroup S] [NormedAddCommGroup W]
    [NormedAddCommGroup U] [NormedSpace ℝ S] [NormedSpace ℝ W] [NormedSpace ℝ U]

/-- On each convex working set the chart derivative stays within `ε` of
one block diagonal operator. Both the operator and its inverse on the
last two blocks may vary with the centre and the time. -/
def DerivativeBlocks (G : MovingChart X S W U) (A : Set X) («λ» χ ν δ ε : ℝ) : Prop :=
  ∀ x ∈ A, ∀ n, Convex ℝ (G.K x n) ∧
    (∀ z ∈ G.K x n, DifferentiableAt ℝ (G.F x n) z) ∧
    ∃ (L : S →L[ℝ] S) (D : W ≃L[ℝ] W) (H : U ≃L[ℝ] U),
      G.B x n = (D.symm.prodCongr H.symm).toContinuousLinearMap ∧
      ‖L‖ ≤ Real.exp (-«λ») ∧
      ‖D.toContinuousLinearMap‖ ≤ Real.exp (-(χ - δ)) ∧
      (∀ w, Real.exp (-(χ + δ)) * ‖w‖ ≤ ‖D w‖) ∧
      (∀ u, Real.exp (-ν) * ‖u‖ ≤ ‖H u‖) ∧
      ∀ z ∈ G.K x n, ‖fderiv ℝ (G.F x n) z -
        L.prodMap (D.toContinuousLinearMap.prodMap H.toContinuousLinearMap)‖ ≤ ε

/-- The slow and middle lower bounds give the same inverse estimate in
every chart. The mean value inequality then controls all chords. -/
theorem Estimates.of_derivative {G : MovingChart X S W U} {A : Set X}
    (hm : DerivativeMargins τ a χ b f «λ» ν η g r δ ε)
    (hd : G.DerivativeBlocks A «λ» χ ν δ ε) :
    G.Estimates A τ a b g η r (Real.exp (b - η) * ε) (Real.exp (b - η)) := by
  have hi (s : ℝ) : (Real.exp (-s) + ε)⁻¹ ≤ Real.exp s := by
    calc
      _ ≤ (Real.exp (-s))⁻¹ := (inv_le_inv₀ (add_pos (Real.exp_pos _) hm.error_pos)
        (Real.exp_pos _)).mpr (le_add_of_nonneg_right hm.error_pos.le)
      _ = _ := by rw [← Real.exp_neg, neg_neg]
  refine ⟨hm.slow_gap, hm.middle_gap, hm.fast_gap, hm.loss_pos.le,
    ⟨hm.weight_gap, (mul_pos (Real.exp_pos _) hm.error_pos).le, hm.error⟩, ?_, ?_⟩
  · intro x hx n
    obtain ⟨_, _, _, D, H, hB, _⟩ := hd x hx n
    rw [hB]
    exact (D.symm.prodCongr H.symm).injective
  · intro x hx n
    obtain ⟨hK, hF, L, D, H, hB, hL, hD, hl, hs, he⟩ := hd x hx n
    rw [hB]
    refine SplitStep.of_fderiv (SplitMargins.of_equiv (A := L) D H hm.error_pos.le
      ((add_le_add hL le_rfl).trans hm.fast) ((add_le_add hD le_rfl).trans hm.middle)
      (fun w => (mul_le_mul_of_nonneg_right hm.lower (norm_nonneg w)).trans (hl w))
      (fun u => (mul_le_mul_of_nonneg_right hm.slow (norm_nonneg u)).trans (hs u))
      (max_le (hi _) ((hi _).trans (Real.exp_le_exp.mpr ?_))) le_rfl) hK hF he
    linarith only [hm.slow_gap, hm.middle_gap, hm.loss_pos]

end

/-- The band width, tolerance and chart rates depend only on the spectral
gaps. They work simultaneously for arbitrary centres and block spaces. -/
theorem exists_derivative_estimates (hν : ν < τ) (ha : τ < a) (hχ : a < χ)
    (hb : χ < b) (hf : b < f) (hl : f < «λ») :
    ∃ η g δ ε : ℝ, 0 ≤ η ∧ f + η ≤ g ∧ 0 < δ ∧ 0 < ε ∧
    ∀ {X S W U : Type} [NormedAddCommGroup S] [NormedAddCommGroup W]
      [NormedAddCommGroup U] [NormedSpace ℝ S] [NormedSpace ℝ W] [NormedSpace ℝ U]
      (G : MovingChart X S W U) {A : Set X},
      G.DerivativeBlocks A «λ» χ ν δ ε → ∃ r κ R, G.Estimates A τ a b g η r κ R := by
  obtain ⟨η, g, r, δ, ε, hm⟩ := band_rate_margins hν ha hχ hb hf hl
  refine ⟨η, g, δ, ε, hm.loss_pos.le, hm.gain, hm.band_pos, hm.error_pos, ?_⟩
  intro X S W U _ _ _ _ _ _ G A hd
  exact ⟨r, _, _, Estimates.of_derivative hm hd⟩

end LedrappierYoung.MovingChart
