import LedrappierYoung.SplitStep

/-!
# Simultaneous margins for the three blocks

A positive distortion rate smaller than the adjacent spectral gaps leaves
room for two intermediate fast rates. The resulting strict exponential
inequalities admit one common positive perturbation tolerance.
-/

namespace LedrappierYoung

/-- Choose rates for the forward and inverse estimates, including the
strict inequality needed to control the inverse error. -/
theorem rate_margins {τ a χ b f «λ» ν : ℝ} (hν : ν < τ) (ha : τ < a)
    (hχ : a < χ) (hb : χ < b) (hf : b < f) («hλ» : f < «λ») :
    ∃ η g r ε : ℝ, 0 < η ∧ 0 < ε ∧ a + η ≤ b - η ∧ b - η < g ∧ f + η ≤ g ∧ g < r ∧
      Real.exp (-«λ») + ε ≤ Real.exp (-r) ∧ Real.exp (-χ) + ε ≤ Real.exp (-(a + η)) ∧
      Real.exp (-(b - η)) + ε ≤ Real.exp (-χ) ∧ Real.exp (-(τ - η)) + ε ≤ Real.exp (-ν) ∧
      Real.exp (b - η) * ε + Real.exp (b - η) * Real.exp (-g) < 1 := by
  obtain ⟨η, hη, hgap⟩ := exists_between (lt_min (sub_pos.mpr hν) (lt_min (sub_pos.mpr ha)
    (lt_min (sub_pos.mpr hχ) (lt_min (sub_pos.mpr hb)
      (lt_min (sub_pos.mpr hf) (sub_pos.mpr «hλ»))))))
  simp only [lt_min_iff] at hgap
  obtain ⟨h₁, _, h₂, h₃, _, h₄⟩ := hgap
  have hντ : ν < τ - η := by linarith only [h₁]
  have haχ : a + η < χ := by linarith only [h₂]
  have hχb : χ < b - η := by linarith only [h₃]
  obtain ⟨g, hfg, hg⟩ := exists_between (show f + η < «λ» by linarith only [h₄])
  obtain ⟨r, hgr, hr⟩ := exists_between hg
  have hbg : b - η < g := by linarith only [hf, hfg, hη]
  have gap {x y : ℝ} (h : x < y) : 0 < Real.exp (-x) - Real.exp (-y) :=
    sub_pos.mpr (Real.exp_lt_exp.mpr (neg_lt_neg h))
  obtain ⟨ε, hε, hsmall⟩ := exists_between (lt_min (gap hr) (lt_min (gap haχ)
    (lt_min (gap hχb) (lt_min (gap hντ) (gap hbg)))))
  simp only [lt_min_iff] at hsmall
  obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := hsmall
  refine ⟨η, g, r, ε, hη, hε, (haχ.trans hχb).le, hbg, hfg.le, hgr,
    add_le_of_le_sub_left e₁.le, add_le_of_le_sub_left e₂.le,
    add_le_of_le_sub_left e₃.le, add_le_of_le_sub_left e₄.le, ?_⟩
  rw [← mul_add]
  have h := mul_lt_mul_of_pos_left (lt_sub_iff_add_lt.mp e₅) (Real.exp_pos (b - η))
  rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h

end LedrappierYoung
