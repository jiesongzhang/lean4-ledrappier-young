import LedrappierYoung.BackwardCharts
import LedrappierYoung.FastDistinction
import LedrappierYoung.RecurrentFormula

/-!
# A band of backward rates

The description uses one coarse relation. It asks for no fine relation
or regularity of the coordinate. The error exponent exceeds the cutoff
for the next faster leaf. A measurable prefactor at each centre controls
all comparisons inside that centre's coarse plaque.
-/

open MeasureTheory Set SmoothDynamics.FastLeaves SmoothDynamics.Subordinate

namespace LedrappierYoung

variable {X : Type} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ X} {U : Set X} {coarse : X → X → Prop} {m : ℕ}
    {a b f χ σ : ℝ} {x y : X} {C M D : ℝ}

/-- A fixed fast error rate, useful for combining local sections. -/
def RateBand (T : X ≃ X) (U : Set X) (coarse : X → X → Prop) (m : ℕ) (χ σ f : ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a → a < χ → χ < b → b < σ →
    ∃ (π : X → Fin m → ℝ) (C : X → ℝ), Measurable π ∧ (∀ x, ‖π x‖ ≤ 1) ∧
      Measurable C ∧ (∀ x, 1 ≤ C x) ∧
      ∀ x ∈ U, ∀ y ∈ U, coarse x y → BackwardControl T x y (dist (π x) (π y)) a b f (C x)

def Band (T : X ≃ X) (U : Set X) (coarse : X → X → Prop) (m : ℕ) (χ σ : ℝ) : Prop :=
  χ < σ ∧ ∃ f > σ, RateBand T U coarse m χ σ f

omit [MeasurableSpace X] in
theorem BackwardControl.weaken (h : BackwardControl T x y D a b f C)
    (hc : 1 ≤ C) (hd : 0 ≤ D) (hm : C ≤ M) {r s : ℝ} (hr : r ≤ a) (hs : s ≤ f) :
    BackwardControl T x y D r b s M := by
  have mono {u v : ℝ} (h : u ≤ v) (n : ℕ) : scale (-v) n ≤ scale (-u) n :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (neg_le_neg h) (Nat.cast_nonneg _))
  have hz := zero_le_one.trans (hc.trans hm)
  constructor
  · intro n
    exact (h.ambient n).trans (mul_le_mul hm (add_le_add
      (mul_le_mul_of_nonneg_right (mono hr n) dist_nonneg) (mono hs n))
      (add_nonneg (mul_nonneg (scale_pos _ _).le dist_nonneg) (scale_pos _ _).le) hz)
  · intro n
    exact (h.upper n).trans (mul_le_mul hm (add_le_add
      (mul_le_mul_of_nonneg_right (mono hr n) hd) (mono hs n))
      (add_nonneg (mul_nonneg (scale_pos _ _).le hd) (scale_pos _ _).le) hz)
  · intro n
    exact (h.lower n).trans (mul_le_mul (mul_le_mul_of_nonneg_right hm (scale_pos _ _).le)
      (add_le_add le_rfl (mono hs n)) (add_nonneg dist_nonneg (scale_pos _ _).le)
      (mul_nonneg hz (scale_pos _ _).le))

/-- A sufficient input in moving charts. Each pair can use its own two
representatives on a transversal. The initial chart may vary with the
rate tolerance. No measurability of the representatives is required. -/
theorem RateBand.of_cones {τ : ℝ} (hg : max 0 τ < χ)
    (hl : ∀ x ∈ U, ∀ y ∈ U, coarse x y → y ∈ leaf T τ x)
    (h : ∀ a b : ℝ, max 0 τ < a → a < χ → χ < b → b < σ →
      ∃ (π : X → Fin m → ℝ) (C : X → ℝ), Measurable π ∧ (∀ x, ‖π x‖ ≤ 1) ∧
        Measurable C ∧ (∀ x, 1 ≤ C x) ∧ ∀ x ∈ U, ∀ y ∈ U, coarse x y →
          ChartDecay T x y τ a (C x) ∧
          ∃ u v, SectionCone T x y u v (dist (π x) (π y)) a b f (C x)) :
    RateBand T U coarse m χ σ f := by
  intro a b _ ha hb hb'
  obtain ⟨r, hr, hr'⟩ := exists_between (max_lt hg ha)
  obtain ⟨π, C, hm, hπ, hC, hc, hp⟩ := h r b ((le_max_left _ _).trans_lt hr) hr' hb hb'
  have hc' (x) : 1 ≤ 4 * C x ^ 2 := by nlinarith [hc x]
  refine ⟨π, fun x => 4 * C x ^ 2, hm, hπ, by fun_prop, hc', ?_⟩
  intro x hx y hy hxy
  obtain ⟨hD, u, v, hs⟩ := hp x hx y hy hxy
  exact (hs.backward (hc x) (hl _ hx _ hy hxy) hD).weaken (hc' x) dist_nonneg le_rfl
    ((le_max_right _ _).trans hr.le) le_rfl

variable [IsProbabilityMeasure μ]

omit [MetricSpace X] in
/-- The prefactor is finite and measurable, with no integrability assumption. -/
private theorem bounded_piece {c : X → ℝ} (hm : Measurable c) {β : ℝ} (hβ : 0 < β) :
    ∃ (K : Set X) (M : ℝ), MeasurableSet K ∧ μ.real Kᶜ < β ∧ 1 ≤ M ∧ ∀ x ∈ K, c x ≤ M := by
  obtain ⟨K, hK, hk, M, h⟩ := uniform_upper_of_ae_bddAbove (μ := μ)
    (f := fun _ => c) (fun _ => hm.aemeasurable)
    (ae_of_all _ fun x => ⟨c x, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩) hβ
  exact ⟨K, max 1 M, hK, hk, le_max_left _ _, fun x hx => (h x hx 0).trans (le_max_right _ _)⟩

/-- The transverse fibres are forced by the rates. A faster leaf lies in
the kernel of the coordinate, and conversely a zero displacement forces
contraction at the error exponent. -/
theorem Band.charts (H : Band T U coarse m χ σ) {fine : X → X → Prop}
    (h : ∀ x ∈ U, ∀ y ∈ U, fine x y ↔ coarse x y ∧ y ∈ leaf T σ x) :
    BackwardCharts μ T U coarse fine m χ := by
  obtain ⟨hs, f, hf, hband⟩ := H
  refine ⟨σ, hs, ?_⟩
  intro a b ha ha' hb hb'
  obtain ⟨π, c, hm, hπ, hc, hc', hp⟩ := hband a b ha ha' hb hb'
  have he (x) (hx : x ∈ U) (y) (hy : y ∈ U) (hxy : coarse x y) :
      π x = π y ↔ y ∈ leaf T σ x :=
    dist_eq_zero.symm.trans ((hp _ hx _ hy hxy).zero_iff (hc' x) dist_nonneg hb'.le hf)
  refine ⟨π, hm, hπ, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨h₁, h₂⟩ := (h x hx y hy).mp hxy
    exact (he x hx y hy h₁).mpr h₂
  · exact fun x hx y hy hxy ht => (h x hx y hy).mpr ⟨hxy, (he x hx y hy hxy).mp ht⟩
  · intro β hβ
    obtain ⟨K, M, hK, hk, hM, hbound⟩ := bounded_piece (μ := μ) hc hβ
    exact ⟨K, M, hK, hk, hM, fun x hx hxu y _ hyu hxy =>
      (hp _ hxu _ hyu hxy).weaken (hc' x) dist_nonneg (hbound x hx) le_rfl hf.le⟩

/-- A band already gives the contraction blocks needed for measurability
and generation of the labels. -/
theorem Band.blocks {I : Type} {w : X → I} {τ : ℝ} (H : Band T U coarse m χ σ)
    (h : ∀ x y, past T w x = past T w y → y ∈ leaf T τ x → coarse x y) :
    Recurrent.Blocks μ T w U τ χ := by
  intro a ha ha'
  obtain ⟨hs, f, hf, hband⟩ := H
  obtain ⟨b, hb, hb'⟩ := exists_between hs
  obtain ⟨π, c, _, hπ, hc, hc', hp⟩ := hband a b (max_lt_iff.mp ha).1 ha' hb hb'
  obtain ⟨K, M, hK, hk, hM, hbound⟩ := bounded_piece (μ := μ) hc zero_lt_one
  have hk' : 0 < μ K := by
    by_contra! hz
    have hzero : μ K = 0 := nonpos_iff_eq_zero.mp hz
    rw [measureReal_def, measure_compl hK (measure_ne_top _ _), hzero,
      tsub_zero, measure_univ, ENNReal.toReal_one] at hk
    exact lt_irrefl _ hk
  have hm := lt_of_lt_of_le zero_lt_one hM
  refine ⟨K, 3*M, hK, hk', by positivity, ?_⟩
  intro x hx hxu y hy he hy' n
  have hi := hp x hxu y hy (h x y he hy')
  have hd : dist (π x) (π y) ≤ 2 := by
    linarith only [dist_le_norm_add_norm (π x) (π y), hπ x, hπ y]
  have hf' : scale (-f) n ≤ scale (-a) n := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (neg_le_neg (ha'.trans (hs.trans hf)).le) (Nat.cast_nonneg _))
  refine ((hi.weaken (hc' x) dist_nonneg (hbound _ hx) le_rfl le_rfl).upper n).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hd (mul_nonneg hm.le (scale_pos (-a) n).le),
    mul_le_mul_of_nonneg_left hf' hm.le]

end LedrappierYoung
