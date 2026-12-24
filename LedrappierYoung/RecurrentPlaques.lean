import LedrappierYoung.RecurrentCode
import LedrappierYoung.ChartDecay

/-!
# Properties of the recurrent partitions

The exact step rule comes from equivariance of fast leaves. Positive
measure blocks control refined diameters by forward visits, and the
entire backward orbit of each atom by past visits.
-/

open MeasureTheory Filter Set Metric InvariantGraphs
open SmoothDynamics.Subordinate SmoothDynamics.FastLeaves

namespace LedrappierYoung.Recurrent

variable {X I : Type} [MetricSpace X] [MeasurableSpace X] {T : X ≃ X} {μ : Measure X}
    {a : X → I} {L : Label X} {τ χ : ℝ} {U E : Set X}

/-- One-step inequalities in moving charts suffice for the block estimates. -/
theorem blocks_of_charts (h : ∀ r : ℝ, max 0 τ < r → r < χ →
    ∃ (K : Set X) (C : ℝ), MeasurableSet K ∧ 0 < μ K ∧ 0 < C ∧
    ∀ x ∈ K, x ∈ U → ∀ y ∈ U, past T a x = past T a y → ChartDecay T x y τ r C) :
    Blocks μ T a U τ χ := by
  intro r hr hr'
  obtain ⟨K, C, hK, hk, hc, hg⟩ := h r hr hr'
  exact ⟨K, C, hK, hk, hc, fun x hx hxu y hy ha => (hg x hx hxu y hy ha).bound⟩

namespace Codes

variable (H : Codes T a τ E L)
include H

theorem same_past (x y : X) (h : L.l x = L.l y) : past T a x = past T a y := by
  rcases (H x y).mp h with rfl | h'
  · rfl
  · exact h'.2.2.1

theorem on_core (x : X) (hx : x ∈ E) (y : X) (hy : y ∈ E) :
    L.l x = L.l y ↔ past T a x = past T a y ∧ y ∈ leaf T τ x := by
  rw [H]
  exact ⟨fun h => h.elim (by rintro rfl; exact ⟨rfl, mem_self _ _ _⟩) fun h' => h'.2.2,
    fun h => Or.inr ⟨hx, hy, h⟩⟩

theorem step (hi : ∀ x, T x ∈ E ↔ x ∈ E) (x y : X) :
    L.l (T x) = L.l (T y) ↔ a (T x) = a (T y) ∧ L.l x = L.l y := by
  rw [H, H, T.injective.eq_iff, hi, hi, mem_apply_iff]
  constructor
  · rintro (rfl | ⟨hx, hy, hp, h⟩)
    · exact ⟨rfl, Or.inl rfl⟩
    · exact ⟨congrFun hp 0, Or.inr ⟨hx, hy, funext fun n => by
        simpa only [past_succ] using congrFun hp (n+1), h⟩⟩
  · rintro ⟨ha, rfl | ⟨hx, hy, hp, h⟩⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨hx, hy, funext ?_, h⟩
      rintro (_ | n)
      · exact ha
      · simpa only [past_succ] using congrFun hp n

theorem back (hi : ∀ x, T x ∈ E ↔ x ∈ E) (x y : X) (h : L.l (T x) = L.l (T y)) :
    L.l x = L.l y := ((H.step hi x y).mp h).2

theorem refines (hi : ∀ x, T x ∈ E ↔ x ∈ E) {P : Block X}
    (hp : ∀ x y, a x = a y → (P.read x = P.read y ↔ a (T x) = a (T y))) :
    RefinesBy T L P := by
  intro x y
  rw [H.step hi]
  exact and_congr_left fun h => (hp _ _ (congrFun (H.same_past _ _ h) 0)).symm

theorem nested [StandardBorelSpace X] {M : Label X} {σ : ℝ}
    (J : Codes T a σ E M) (hs : σ ≤ τ) : M.alg ≤ L.alg := by
  apply Fast.algebra_le M.meas L.meas
  intro x y h
  apply (J _ _).mpr
  exact ((H _ _).mp h).imp_right fun p =>
    ⟨p.1, p.2.1, p.2.2.1, leaf_antitone hs p.2.2.2⟩

theorem block (hs : E ⊆ U) (hb : Blocks μ T a U τ χ) (hc : max 0 τ < χ)
    {r : ℝ} (hr : r < χ) :
    ∃ (K : Set X) (C : ℝ), MeasurableSet K ∧ 0 < μ K ∧ 0 < C ∧
      ∀ x ∈ K, ∀ y, L.l x = L.l y → ∀ n : ℕ,
        dist (T.symm^[n] x) (T.symm^[n] y) ≤ C * scale (-r) n := by
  obtain ⟨s, hr', hs'⟩ := exists_between (max_lt hc hr)
  obtain ⟨hτ, hr₁⟩ := max_lt_iff.mp hr'
  obtain ⟨K, C, hK, hk, hC, h⟩ := hb s hτ hs'
  refine ⟨K, C, hK, hk, hC, ?_⟩
  intro x hx y he n
  rcases (H x y).mp he with rfl | ⟨h₁, h₂, hp, hf⟩
  · rw [dist_self]
    exact (mul_pos hC (scale_pos _ _)).le
  exact (h x hx (hs h₁) y (hs h₂) hp hf n).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (neg_le_neg hr₁.le) (Nat.cast_nonneg _))) hC.le)

variable [IsProbabilityMeasure μ]

theorem shrinks (ht : Ergodic T μ) (hi : ∀ x, T x ∈ E ↔ x ∈ E)
    (hs : E ⊆ U) (hb : Blocks μ T a U τ χ) (hc : max 0 τ < χ) : Shrinks μ T L χ :=
  shrinks_of_returns ht (H.back hi) (max_lt_iff.mp hc).1 fun _ _ hr => H.block hs hb hc hr

/-- The chosen threshold may be well below χ. Every point of a typical
atom still contracts at every rate strictly below χ. -/
theorem fast [CompactSpace X] [BorelSpace X] (ht : Ergodic T.symm μ)
    (hi : ∀ x, T x ∈ E ↔ x ∈ E) (hs : E ⊆ U)
    (hb : Blocks μ T a U τ χ) (hc : max 0 τ < χ) {s : ℝ} (hs' : s < χ) :
    ∀ᵐ x ∂μ, ∀ y, L.l x = L.l y → y ∈ leaf T s x := by
  obtain ⟨r, hr, hr'⟩ := exists_between (max_lt (max_lt_iff.mp hc).1 hs')
  obtain ⟨K, C, hK, hk, hC, h⟩ := H.block hs hb hc hr'
  have hback (x y : X) (he : L.l x = L.l y) : L.l (T.symm x) = L.l (T.symm y) :=
    H.back hi _ _ (by simpa only [T.apply_symm_apply])
  obtain ⟨B, _, he⟩ := return_envelope ht hback hK hk (max_lt_iff.mp hr).1 hC h
  filter_upwards [he] with x hx y hy
  have h0 := dist_nonneg.trans (hx x rfl 0)
  refine mem_iff_exp_bound.mpr ⟨r, (max_lt_iff.mp hr).2, B x, by simpa [scale] using h0,
    Eventually.of_forall fun n => ?_⟩
  rw [mul_comm (-r)]
  exact hx y hy n

end Codes

/-- Exponential shrinking at almost every centre implies separation on
a measurable set of full measure. -/
theorem separates_of_shrinks [IsProbabilityMeasure μ] (h : Shrinks μ T L χ) (hc : 0 < χ) :
    ∃ V : Set X, MeasurableSet V ∧ (∀ᵐ x ∂μ, x ∈ V) ∧
      Set.InjOn (fun x (n : ℕ) => L.l (T^[n] x)) V := by
  obtain ⟨N, hn, hm, hz⟩ := exists_measurable_superset_of_null (ae_iff.mp (h _ (half_pos hc)))
  refine ⟨Nᶜ, hm.compl, measure_eq_zero_iff_ae_notMem.mp hz, ?_⟩
  intro x hx y _ hxy
  have hx' : ∀ᶠ n in atTop, ∀ y, L.l (T^[n] y) = L.l (T^[n] x) →
      dist y x < scale (-χ + χ / 2) n := of_not_not fun hbad => hx (hn hbad)
  have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.atTop_mul_const (half_pos hc))
  apply Eq.symm
  apply dist_le_zero.mp
  apply ge_of_tendsto ht
  filter_upwards [hx'] with n h
  simpa [scale, show -χ + χ / 2 = -(χ / 2) by ring] using (h y (congrFun hxy n).symm).le

end LedrappierYoung.Recurrent
