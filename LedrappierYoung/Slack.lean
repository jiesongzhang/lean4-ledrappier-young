import RateBridge

/-!
# Passing from fixed tolerances to subexponential losses

The exceptional time and even the partitions used in a mass comparison
may depend on the tolerance. A countable diagonal argument gives the
pointwise radii needed in the relative dimension criterion.
-/

open MeasureTheory Filter Set InvariantGraphs.RateBridge SmoothDynamics.GrowthTransport
open scoped Topology

namespace LedrappierYoung

noncomputable def scale (a : ℝ) (n : ℕ) : ℝ := Real.exp (n * a)

theorem scale_pos (a : ℝ) (n : ℕ) : 0 < scale a n := Real.exp_pos _

private theorem varying_scale {a : ℕ → ℝ} {r : ℝ} (h : Tendsto a atTop (𝓝 r)) :
    HasRate (fun n => scale (a n) n) r := by
  refine ⟨.of_forall fun n => scale_pos _ _, h.congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [scale, Real.log_exp, inv_mul_cancel_left₀ (Nat.cast_pos.mpr hn).ne']

theorem scale_rate (a : ℝ) : HasRate (scale a) a := varying_scale tendsto_const_nhds

theorem rate_le_scale {u : ℕ → ℝ} {a b : ℝ} (hu : HasRate u a) (h : a < b) :
    ∀ᶠ n in atTop, u n ≤ scale b n := by
  filter_upwards [hu.1, hu.tendsto_log_div.eventually_lt_const h,
    eventually_gt_atTop 0] with n hn ht hn'
  exact (Real.log_le_iff_le_exp hn).mp ((div_lt_iff₀' (Nat.cast_pos.mpr hn')).mp ht).le

theorem ae_of_large_sets {X : Type} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {p : X → Prop} (h : ∀ b > 0, ∃ V : Set X, μ.real Vᶜ < b ∧
      ∀ᵐ x ∂μ, x ∈ V → p x) : ∀ᵐ x ∂μ, p x := by
  rw [ae_iff, ← measureReal_eq_zero_iff]
  by_contra hn
  obtain ⟨V, hv, hp⟩ := h _ (lt_of_le_of_ne measureReal_nonneg (Ne.symm hn))
  have hm : μ {x | ¬ p x} ≤ μ Vᶜ := measure_mono_ae (by
    filter_upwards [hp] with x hx
    exact fun hbad hmem => hbad (hx hmem))
  exact hv.not_ge (ENNReal.toReal_mono (measure_ne_top _ _) hm)

/-- Both tests allow a fixed error ε per unit time. -/
def AtScale (χ ε : ℝ) (u v : ℝ → ℝ) (a b : ℕ → ℝ) (n : ℕ) : Prop :=
  u (scale (-χ-ε) n) * b n ≤ scale ε n * (v (scale (-χ+ε) n) * a n) ∧
  v (scale (-χ-ε) n) * a n ≤ scale ε n * (u (scale (-χ+ε) n) * b n)

theorem ae_relative_of_slack {X : Type} [MeasurableSpace X] {μ : Measure X}
    {χ : ℝ} {u v : X → ℝ → ℝ} {a b : X → ℕ → ℝ}
    (h : ∀ ε > 0, ∀ᵐ x ∂μ, ∀ᶠ n in atTop, AtScale χ ε (u x) (v x) (a x) (b x) n) :
    ∀ᵐ x ∂μ, Relative χ (u x) (v x) (a x) (b x) := by
  classical
  let e (k : ℕ) := 1 / ((k : ℝ) + 1)
  filter_upwards [ae_all_iff.mpr fun k : ℕ => h (e k) (by unfold e; positivity)] with x hx
  let p (n k : ℕ) := AtScale χ (e k) (u x) (v x) (a x) (b x) n
  let j n := Nat.findGreatest (p n) n
  have hj : Tendsto j atTop atTop := by
    refine tendsto_atTop.mpr fun k => ?_
    filter_upwards [hx k, eventually_ge_atTop k] with n hn hn'
    exact Nat.le_findGreatest hn' hn
  have he : Tendsto (fun n => e (j n)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hj
  have hs : ∀ᶠ n in atTop, p n (j n) :=
    (hx 0).mono fun n hn => Nat.findGreatest_spec (Nat.zero_le _) hn
  exact ⟨_, _, _, varying_scale (by simpa using (tendsto_const_nhds (x := -χ)).sub he :
    Tendsto (fun n => -χ - e (j n)) atTop (𝓝 (-χ))),
    varying_scale (by simpa using (tendsto_const_nhds (x := -χ)).add he :
    Tendsto (fun n => -χ + e (j n)) atTop (𝓝 (-χ))), varying_scale he,
    hs.mono fun _ h => h.1, hs.mono fun _ h => h.2⟩

end LedrappierYoung
