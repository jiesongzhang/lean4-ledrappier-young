import LedrappierYoung.WindowChart
import LedrappierYoung.HolderBound

/-!
# Transverse codes at exponential scales

The recording precision p can be smaller than the ambient precision r.
The window chart recovers a test at later times. At time zero, small
ambient balls must fit into padded coordinate cells on countably many
pieces. Neither requirement mentions a one-step map between transversals.
-/

open Filter MeasureTheory InvariantGraphs ErgodicTheory.Entropy Set
open SmoothDynamics.GrowthTransport SmoothDynamicsErgodic
open scoped Topology

namespace LedrappierYoung

variable {X : Type} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ X} {L F : Label X} {m : ℕ} {χ : ℝ}

/-- The constant 1/8 is the padding fraction in the transverse grid. -/
def WindowBound (μ : Measure X) (T : X ≃ X) (L F : Label X) (m : ℕ) (χ : ℝ) : Prop :=
  ∀ r > χ, ∃ p : ℝ, 0 < p ∧ p ≤ r ∧ ∃ (G : WindowChart μ T L F m p) (K : ℕ → Set X),
    (∀ x y, F.l x = F.l y → G.π x = G.π y) ∧
    (∀ k, MeasurableSet (K k)) ∧
    ∀ᵐ x ∂μ, ∃ k, x ∈ K k ∧ ∀ᶠ n in atTop, ∀ y ∈ K k, L.l y = L.l x →
      dist y x ≤ scale (-r) n → dist (G.π y) (G.π x) < scale (-p) n / 8

theorem eventually_mul_scale_lt {a b C : ℝ} (hc : 0 < C) (hab : a < b) :
    ∀ᶠ n in atTop, C * scale a n < scale b n := by
  obtain ⟨c, ha, hb⟩ := exists_between hab
  filter_upwards [rate_le_scale ((hasRate_const hc).mul (scale_rate a))
    (by simpa using ha : 0 + a < c), eventually_gt_atTop 0] with n hn hn'
  exact hn.trans_lt (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hb (Nat.cast_pos.mpr hn')))

variable [StandardBorelSpace X] [IsProbabilityMeasure μ]

omit [StandardBorelSpace X] in
/-- The Hölder and integrable log expansion assumptions of the earlier
criterion imply both finite-window requirements. -/
theorem HolderBound.windows (H : HolderBound μ T L F m χ) (ht : Ergodic T μ)
    (back : ∀ x y, L.l (T x) = L.l (T y) → L.l x = L.l y)
    (hχ : 0 < χ) : WindowBound μ T L F m χ := by
  intro r hr
  obtain ⟨s, hs, hsr⟩ := exists_between hr
  obtain ⟨G, α, K, hα, hα', hmean, hg, hK, hadapt⟩ := H s hs
  have hp : 0 < α * s := mul_pos hα (hχ.trans hs)
  refine ⟨α * s, hp, (mul_le_of_le_one_left (hχ.trans hs).le hα').trans hsr.le,
    G.window back ht hp hmean, K, hg, hK, ?_⟩
  filter_upwards [hadapt] with x hx
  obtain ⟨k, hk, B, hb, hπ⟩ := hx
  have hexp : -r * α < -(α * s) := by
    rw [neg_mul, mul_comm α]
    exact neg_lt_neg (mul_lt_mul_of_pos_right hsr hα)
  refine ⟨k, hk, ?_⟩
  filter_upwards [eventually_mul_scale_lt (show 0 < 8 * B by positivity) hexp] with n hn
  intro y hy he hd
  apply (hπ y hy he).trans_lt
  rw [lt_div_iff₀' (by norm_num : (0:ℝ) < 8), ← mul_assoc]
  have hpow : dist y x ^ α ≤ scale (-r * α) n := by
    rw [scale, ← mul_assoc, Real.exp_mul]
    exact Real.rpow_le_rpow dist_nonneg hd hα.le
  exact (mul_le_mul_of_nonneg_left hpow (by positivity)).trans_lt hn

/-- Count the transverse cells only for the rank bound. -/
theorem WindowBound.entropy_gap {I : Type} [Fintype I]
    (H : WindowBound μ T L F m χ) (ht : Ergodic T μ)
    (P : MeasurePartition μ I)
    (hstep : L.alg ⊔ generatedSigmaAlgebra μ P ≤ L.alg.comap T) :
    condEntropy μ L.alg P.cells - condEntropy μ F.alg P.cells ≤ χ * m := by
  apply ge_of_tendsto (f := fun r : ℝ => r * m)
    (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.mul continuous_const |>.tendsto χ)
      (s := Ioi χ))
  filter_upwards [self_mem_nhdsWithin] with r hr
  obtain ⟨_, hp, hpr, G, _⟩ := H r hr
  exact ((G.resolves ht hp).entropy_gap ht.toMeasurePreserving P hstep
    G.measurable G.full G.separates).trans (mul_le_mul_of_nonneg_right hpr (by positivity))

end LedrappierYoung
