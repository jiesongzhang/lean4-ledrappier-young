import LedrappierYoung.LyapunovGrowthShift

/-!
# Growth rates on sums of Oseledets spaces

Two nonzero terms with distinct exponential rates cannot cancel at the
larger rate. Induction on a finite band gives an actual limit in each time
direction. The two limits may come from different exponent spaces.
-/

open MeasureTheory Filter ErgodicTheory
open scoped Topology Matrix.Norms.L2Operator

namespace LedrappierYoung

section Linear

variable {E : Type} [NormedAddCommGroup E]

/-- The faster summand determines the rate. Eventually the norm of the sum
is between one half and twice the norm of that summand. -/
theorem tendsto_log_norm_add_of_lt {u v : ℕ → E} {a b : ℝ}
    (hu : ∀ n, u n ≠ 0) (hv : ∀ n, v n ≠ 0) (hab : a < b)
    (ha : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log ‖u n‖) atTop (𝓝 a))
    (hb : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log ‖v n‖) atTop (𝓝 b)) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log ‖u n + v n‖) atTop (𝓝 b) := by
  have h₂ : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log 2) atTop (𝓝 0) := by
    simpa only [zero_mul, Function.comp_apply] using (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const (Real.log 2)
  have hsmall : ∀ᶠ n in atTop, 2 * ‖u n‖ < ‖v n‖ := by
    filter_upwards [(h₂.add ha).eventually_lt hb (by rwa [zero_add]),
      eventually_gt_atTop 0] with n hn hn₀
    have hp := norm_pos_iff.mpr (hu n)
    rw [← mul_add, ← Real.log_mul (by norm_num) hp.ne'] at hn
    exact (Real.log_lt_log_iff (by positivity) (norm_pos_iff.mpr (hv n))).mp
      ((mul_lt_mul_iff_right₀ (by positivity : (0 : ℝ) < (n : ℝ)⁻¹)).mp hn)
  have hclose : ∀ᶠ n in atTop, ‖v n‖ ≤ 2 * ‖u n + v n‖ ∧
      ‖u n + v n‖ ≤ ‖v n‖ * 2 ∧ 0 < ‖u n + v n‖ := by
    filter_upwards [hsmall] with n hn
    have hh := norm_sub_norm_le (v n) (u n + v n)
    rw [sub_add_cancel_right, norm_neg] at hh
    refine ⟨?_, ?_, ?_⟩
    · linarith only [hh, hn]
    · linarith only [hn, norm_add_le (u n) (v n), norm_nonneg (u n)]
    · linarith only [hh, hn, norm_nonneg (u n)]
  have hlow := hb.sub h₂
  have hhigh := hb.add h₂
  rw [sub_zero] at hlow
  rw [add_zero] at hhigh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [hclose] with n hn
    rw [← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [sub_le_iff_le_add', ← Real.log_mul (by norm_num) hn.2.2.ne']
    exact Real.log_le_log (norm_pos_iff.mpr (hv n)) hn.1
  · filter_upwards [hclose] with n hn
    rw [← mul_add, ← Real.log_mul (norm_pos_iff.mpr (hv n)).ne' (by norm_num)]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hn.2.2 hn.2.1) (by positivity)

variable [NormedSpace ℝ E]

/-- A finite sum of spaces with distinct pure growth rates has no new
rates. No independence hypothesis on the spaces is needed. -/
theorem band_rate {ι : Type} {V : ι → Submodule ℝ E} {r : ι → ℝ}
    {P : ℕ → E →L[ℝ] E} (hinj : ∀ n, Function.Injective (P n))
    (hr : Function.Injective r)
    (hp : ∀ i, ∀ v ∈ V i, v ≠ 0 →
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log ‖P n v‖) atTop (𝓝 (r i)))
    {I : Finset ι} {v : E} (hv : v ∈ ⨆ i ∈ I, V i) (hv₀ : v ≠ 0) :
    ∃ i ∈ I, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log ‖P n v‖) atTop (𝓝 (r i)) := by
  classical
  have hne {w : E} (hw : w ≠ 0) (n : ℕ) : P n w ≠ 0 :=
    fun h => hw (hinj n (h.trans (map_zero _).symm))
  induction I using Finset.induction_on generalizing v with
  | empty => exact (hv₀ (by simpa using hv)).elim
  | @insert i I hi ih =>
    rw [Finset.iSup_insert] at hv
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hv
    by_cases hu₀ : u = 0
    · rw [hu₀, zero_add] at hv₀ ⊢
      obtain ⟨j, hj, ht⟩ := ih hw hv₀
      exact ⟨j, Finset.mem_insert_of_mem hj, ht⟩
    by_cases hw₀ : w = 0
    · rw [hw₀, add_zero]
      exact ⟨i, Finset.mem_insert_self .., hp i u hu hu₀⟩
    obtain ⟨j, hj, htw⟩ := ih hw hw₀
    have htu := hp i u hu hu₀
    have hij : r i ≠ r j := fun h => hi (hr h ▸ hj)
    rcases lt_or_gt_of_ne hij with h | h
    · refine ⟨j, Finset.mem_insert_of_mem hj, ?_⟩
      simp only [map_add]
      exact tendsto_log_norm_add_of_lt (hne hu₀) (hne hw₀) h htu htw
    · refine ⟨i, Finset.mem_insert_self .., ?_⟩
      rw [add_comm u w]
      simp only [map_add]
      exact tendsto_log_norm_add_of_lt (hne hw₀) (hne hu₀) h htw htu

end Linear

variable {X : Type} [MeasurableSpace X] {d k : ℕ} {T : X ≃ᵐ X}
    {A : X → Matrix (Fin d) (Fin d) ℝ} {x : X}
    {lam : Fin k → ℝ} {E : Fin k → X → Submodule ℝ (EuclideanSpace ℝ (Fin d))}

local notation "Ambient" => EuclideanSpace ℝ (Fin d)

/-- At a regular point of the two-sided splitting, a nonzero vector in a
band has two rates from that band. Positive indices in `backwardOrbitCLM`
mean backward iterates, so the first rate carries a minus sign. -/
theorem band_rates (hA : ∀ y, (A y).det ≠ 0) (hanti : StrictAnti lam)
    (hp : ∀ i, ∀ v ∈ E i x, v ≠ 0 →
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
        Real.log ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (cocycle A T n x) v‖) atTop (𝓝 (lam i)) ∧
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
        (cocycle A T n ((⇑T.symm)^[n] x))⁻¹ v‖) atTop (𝓝 (-lam i)))
    {I : Finset (Fin k)} {v : Ambient} (hv : v ∈ ⨆ i ∈ I, E i x) (hv₀ : v ≠ 0) :
    ∃ i ∈ I, ∃ j ∈ I,
      Tendsto (fun n : ℕ => Real.log ‖backwardOrbitCLM A T x n v‖ / (n : ℝ))
        atTop (𝓝 (-lam i)) ∧
      Tendsto (fun n : ℕ => Real.log ‖backwardOrbitCLM A T x (-(n : ℤ)) v‖ / (n : ℝ))
        atTop (𝓝 (lam j)) := by
  have hinj (n : ℤ) : Function.Injective (backwardOrbitCLM A T x n) :=
    cocycleZ_injective hA T x (-n)
  have hb (i) (w : Ambient) (hw : w ∈ E i x) (hw₀ : w ≠ 0) :
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log ‖backwardOrbitCLM A T x n w‖)
        atTop (𝓝 (-lam i)) := by
    simp only [backwardOrbitCLM, cocycleZ_neg, cocycle_backwardGen]
    exact (hp i w hw hw₀).2
  have hf (i) (w : Ambient) (hw : w ∈ E i x) (hw₀ : w ≠ 0) :
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log ‖backwardOrbitCLM A T x (-(n : ℤ)) w‖)
        atTop (𝓝 (lam i)) := by
    simp only [backwardOrbitCLM, neg_neg, cocycleZ_natCast]
    exact (hp i w hw hw₀).1
  obtain ⟨i, hi, hbi⟩ := band_rate (V := fun i => E i x)
    (P := fun n => backwardOrbitCLM A T x n) (fun n => hinj n)
    (neg_injective.comp hanti.injective) hb hv hv₀
  obtain ⟨j, hj, hfj⟩ := band_rate (V := fun i => E i x)
    (P := fun n => backwardOrbitCLM A T x (-(n : ℤ))) (fun n => hinj _)
    hanti.injective hf hv hv₀
  refine ⟨i, hi, j, hj, ?_⟩
  simp only [div_eq_inv_mul]
  exact ⟨hbi, hfj⟩

/-- The two-sided splitting has one regular set for every finite band.
The equivariance statement is retained for changing coordinates along
the orbit. -/
theorem oseledets_band_rates {μ : Measure X} [IsProbabilityMeasure μ]
    (hT : Ergodic T μ) (A : X → Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ y, (A y).det ≠ 0) (hmeas : Measurable A)
    (hint : IntegrableLogNorm A μ) (hint' : IntegrableLogNorm (fun y => (A y)⁻¹) μ) :
    ∃ (k : ℕ) (lam : Fin k → ℝ) (E : Fin k → X → Submodule ℝ Ambient),
      StrictAnti lam ∧ (∀ i, MeasurableSubspace (E i)) ∧
      ∀ᵐ x ∂μ, DirectSum.IsInternal (fun i => E i x) ∧ (∀ i, E i x ≠ ⊥) ∧
        (∀ i, Submodule.map (Matrix.toEuclideanCLM (𝕜 := ℝ) (A x)).toLinearMap (E i x)
          = E i (T x)) ∧
        ∀ I : Finset (Fin k), ∀ v ∈ (⨆ i ∈ I, E i x), v ≠ 0 →
          ∃ i ∈ I, ∃ j ∈ I,
            Tendsto (fun n : ℕ => Real.log ‖backwardOrbitCLM A T x n v‖ / (n : ℝ))
              atTop (𝓝 (-lam i)) ∧
            Tendsto (fun n : ℕ => Real.log ‖backwardOrbitCLM A T x (-(n : ℤ)) v‖ / (n : ℝ))
              atTop (𝓝 (lam j)) := by
  obtain ⟨k, lam, E, hanti, hm, hreg⟩ := oseledets_splitting hT A hA hmeas hint hint'
  refine ⟨k, lam, E, hanti, hm, ?_⟩
  filter_upwards [hreg] with x hx
  obtain ⟨hd, hn, he, hp⟩ := hx
  exact ⟨hd, hn, he, fun _ _ hv hv₀ => band_rates hA hanti hp hv hv₀⟩

end LedrappierYoung
