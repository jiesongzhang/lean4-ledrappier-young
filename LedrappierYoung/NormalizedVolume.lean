import LedrappierYoung.OrbitVolume
import LedrappierYoung.ScaledChord
import LedrappierYoung.ChartConstruction

/-!
# Lower tube volume from the unnormalized chart data

All estimates are based at the return point. The change of frame in
the determinant telescopes. The last inverse frame is nonexpanding,
and the initial frame contributes a fixed loss.
-/

noncomputable section

open MeasureTheory Metric Set

namespace LedrappierYoung

local notation "S(" m ")" => EuclideanSpace ℝ (Fin m)

variable {m : ℕ} {X W V : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    [NormedAddCommGroup W] [NormedAddCommGroup V]
    [InnerProductSpace ℝ W] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ W] [FiniteDimensional ℝ V]
    [MeasurableSpace W] [MeasurableSpace V] [BorelSpace W] [BorelSpace V]
    {T : X ≃ᵐ X} {U : Set X} {A : X → S(m) ≃L[ℝ] S(m)}
    {D : X → W ≃L[ℝ] W} {H : X → V ≃L[ℝ] V}
    {c b σ ξ χ l ν δ η ε α K M τ a a' v : ℝ}

variable {θ g k₀ : ℝ}

set_option maxHeartbeats 1400000 in
theorem RawCharts.tube_lower {Hcost : X → ℝ}
    {d : X → Set X} {p : X → X → S(m) × W × V}
    {f : X → S(m) × W × V → S(m) × W × V} {C : X → ℝ} {B : ℝ}
    (G : RawCharts (S := S(m)) T.toEquiv U d p f D H C B θ)
    (F : VariableDerivative (S := S(m)) T.toEquiv U f A D H Hcost M α)
    (ht : MeasurePreserving T μ μ)
    (hu : MeasurableSet U) (hf : ∀ᵐ x ∂μ, x ∈ U) (hv : ∀ x, T x ∈ U ↔ x ∈ U)
    (GS : BlockGrowth T.toEquiv U A c σ K) (GW : BlockGrowth T.toEquiv U D (-χ) 0 K)
    (GV : BlockGrowth T.toEquiv U H b ξ K) (hfast : c + σ < -l) (hslow : -ν < b - ξ)
    (hmargin : MovingChart.DerivativeMargins τ a χ a' v l ν η g k₀ δ ε)
    (hl : θ < η) (hv' : 0 < v) {L₀ : X → ℝ} (hA : ∀ x, blockLog (A x) = -L₀ (T.symm x)) :
    TubeLower μ T v m L₀ := by
  have hd := hmargin.band_pos
  have he := hmargin.error_pos
  have hg := (add_pos hv' hmargin.loss_pos).trans_le hmargin.gain
  obtain ⟨t, ht₀, h⟩ := exists_between (lt_min (half_pos hd)
    (lt_min (half_pos (sub_pos.mpr hl))
      (lt_min (half_pos (sub_pos.mpr hfast)) (half_pos (sub_pos.mpr hslow)))))
  simp only [lt_min_iff] at h
  obtain ⟨Y, J, r, P, Q, R, hY, L, _, herr, hP, hQ, hR⟩ :=
    normal_blocks_variable F.cost ht (ht.symm T) hu hf hv GS GW GV ht₀ ht₀ F.size F.exponent he
  have hself (x : X) (hx : x ∈ Y) : Follows T.toEquiv d p r x x :=
    L.follows_self (fun _ hy => G.origin _ (hY hy)) hx
  have hz : MapsTo (id : X → X) Y Y := fun _ hx => hx
  let N := normalChart T.toEquiv id d p f D H P Q R
  let C₀ (x : X) := 4 / r x ^ 2 * C x
  have hb : N.Atlas T.toEquiv Y Eq g η B C₀ :=
    (G.atlas (pairs := Eq) hY L hP hQ hR ht₀.le hg.le L.patch measurable_id hz hself
      (fun _ _ _ _ eq => eq)).increase (by linarith)
  have hD : N.DerivativeBlocks Y l χ ν δ ε :=
    F.blocks hY L herr hP hQ hR (by linarith) (by linarith) (by linarith) hz
  have hE := MovingChart.Estimates.of_derivative hmargin hD
  let K₀ := Real.exp (-(c - (σ+t+t))) * ε
  have hK : 0 < K₀ := mul_pos (Real.exp_pos _) he
  refine hb.tube_lower hE L.full hg hmargin.gain ?_ ?_ hK F.exponent
    (A := adaptedStep T.toEquiv A P) ?_ ?_
  · intro x hx n
    let y := T.symm^[n] x
    change jointFrame P Q R y (p y y) = 0
    rw [(G.origin y (hY (L.mem hx n))).2, map_zero]
  · intro x hx n y hy z hz'
    let q := T.symm^[n] x
    have hq : q ∈ Y := L.mem hx n
    have h := hb.read_bound q hq 0 y hy z hz'
    rw [scale, Nat.cast_zero, zero_mul, Real.exp_zero, mul_one] at h
    exact h
  · intro x hx n ρ hρ hρ' z hz' w hw hzw
    exact F.scaled_chord hY L herr hP hQ hR (L.mem hx n) hρ hρ' hz' hw hzw
  · intro x hx
    refine ⟨blockLog (P x), fun n => ?_⟩
    rw [sum_blockLog_adaptedStep T A P hA]
    have h₀ : ‖(P (T.symm^[n] x)).symm.toContinuousLinearMap‖ ≤ 1 :=
      (hP.inverse _ (L.mem hx n)).trans (by
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4), one_mul]
        exact (L.small _).trans (by norm_num))
    exact sub_le_sub (le_add_of_nonneg_right (blockLog_nonneg h₀)) le_rfl

end LedrappierYoung
