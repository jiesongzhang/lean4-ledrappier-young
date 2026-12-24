import LedrappierYoung.DelayedControl

/-!
# One conull set suffices for the continuum of band tests

First use rational inner margins. Countably many representatives and
delays suffice. Weakening the rates leaves the resulting coordinates
and their measurable prefactors unchanged.
-/

open MeasureTheory Set Filter SmoothDynamics.FastLeaves SmoothDynamics.Subordinate
open scoped Topology

namespace LedrappierYoung.Recurrent

variable {X I : Type} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ X} {w : X → I} {U Y : Set X} {ρ C : X → ℝ}
    {a b f s ζ τ χ σ : ℝ} {m : ℕ}

variable {pairs : X → X → Prop}

theorem ControlAt.relax {a' b' : ℝ} (H : ControlAt T U pairs m a b f)
    (ha : a' ≤ a) (hb : b ≤ b') : ControlAt T U pairs m a' b' f := by
  obtain ⟨π, L, hm, hp, hL, hl, h⟩ := H
  refine ⟨π, L, hm, hp, hL, hl, ?_⟩
  intro x hx y hy hxy
  have h₁ := (h x hx y hy hxy).weaken (hl x) dist_nonneg le_rfl ha le_rfl
  refine ⟨h₁.ambient, h₁.upper, fun n => (h₁.lower n).trans ?_⟩
  have he : scale b n ≤ scale b' n :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (zero_le_one.trans (hl x)))
    (add_nonneg dist_nonneg (scale_pos _ _).le)

/-- The local inequality may use a separate conull domain at each pair
of rates. The resulting band works on a single measurable domain. -/
theorem common_band (hg : max 0 τ < χ)
    (h : ∀ a b : ℝ, max 0 τ < a → a < χ → χ < b → b < σ →
      ∃ V : Set X, MeasurableSet V ∧ (∀ᵐ x ∂μ, x ∈ V) ∧ ControlAt T V pairs m a b f) :
    ∃ V : Set X, MeasurableSet V ∧ (∀ᵐ x ∂μ, x ∈ V) ∧ RateBand T V pairs m χ σ f := by
  let J := {p : ℚ × ℚ // max 0 τ < (p.1 : ℝ) ∧ (p.1 : ℝ) < χ ∧
    χ < (p.2 : ℝ) ∧ (p.2 : ℝ) < σ}
  choose V hm hv hc using fun p : J => h _ _ p.property.1 p.property.2.1
    p.property.2.2.1 p.property.2.2.2
  refine ⟨⋂ p, V p, MeasurableSet.iInter hm,
    (ae_all_iff.mpr hv).mono (fun x hx => mem_iInter.mpr hx), ?_⟩
  intro a b _ ha hb hb'
  obtain ⟨c, h₁, h₂⟩ := exists_rat_btwn (max_lt hg ha)
  obtain ⟨d, h₃, h₄⟩ := exists_rat_btwn hb
  let j : J := ⟨(c,d), (max_lt_iff.mp h₁).1, h₂, h₃, h₄.trans hb'⟩
  obtain ⟨π,L,hπ,hp,hL,hl,hc'⟩ := (hc j).relax (max_lt_iff.mp h₁).2.le h₄.le
  exact ⟨π,L,hπ,hp,hL,hl,fun x hx y hy => hc' x (mem_iInter.mp hx j) y (mem_iInter.mp hy j)⟩

variable [CompactSpace X] [BorelSpace X] [MeasurableSpace I] [StandardBorelSpace I]
    [Countable I] [IsProbabilityMeasure μ]

theorem PastDecay.band (D : PastDecay μ T w s)
    (ht : Measurable T) (hbwd : Measurable T.symm)
    (hi : ∃ M : ℝ, 0 < M ∧ ∀ x y, dist (T.symm x) (T.symm y) ≤ M * dist x y)
    (hw : Measurable w) (hs : ζ < s)
    (hp : ∀ x y, pairs x y → past T w x = past T w y ∧ y ∈ leaf T τ x)
    (hg : max 0 τ < χ) (hσ : χ < σ) (hf : σ < f)
    (L : ∀ a b : ℝ, max 0 τ < a → a < χ → χ < b → b < σ →
      LocalControl μ T m τ a b f ζ) :
    ∃ V : Set X, MeasurableSet V ∧ (∀ᵐ x ∂μ, x ∈ V) ∧ Band T V pairs m χ σ := by
  have hχ := (max_lt_iff.mp hg).1
  obtain ⟨V, hm, hv, h⟩ := common_band (μ := μ) (σ := σ) hg (fun a b ha ha' hb hb' =>
    (L _ _ ha ha' hb hb').on_past ht hbwd hi hw D hs (max_lt_iff.mp ha).1
      (hχ.trans hb) ((hχ.trans hσ).trans hf) hp)
  exact ⟨V, hm, hv, hσ, f, hf, h⟩

end LedrappierYoung.Recurrent
