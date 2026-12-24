import LedrappierYoung.ChartCompare
import SmoothDynamicsErgodic.ReturnWindow

/-!
# Shrinking refined atoms from visits to contracting fibres

At an intermediate time close to the end of a long orbit segment, the
centre visits a positive-measure set where its fibre contracts backwards.
Agreement of the final labels implies agreement at that visit, so a single
return controls the whole refined atom.
-/

open MeasureTheory Filter InvariantGraphs SmoothDynamicsErgodic
open SmoothDynamics.GrowthTransport

namespace LedrappierYoung

variable {X : Type} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ X} {L : Label X}

/-- Backward contraction at every rate below `χ` on positive-measure sets
suffices for almost sure shrinking at rate `χ`. Both the set and the
contraction constant may depend on the chosen rate. -/
theorem shrinks_of_returns (ht : Ergodic T μ)
    (hback : ∀ x y, L.l (T x) = L.l (T y) → L.l x = L.l y)
    {χ : ℝ} (hχ : 0 < χ)
    (h : ∀ r : ℝ, 0 < r → r < χ → ∃ (K : Set X) (C : ℝ),
      MeasurableSet K ∧ 0 < μ K ∧ 0 < C ∧ ∀ x ∈ K, ∀ y, L.l x = L.l y →
        ∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] y) ≤ C * scale (-r) n) :
    Shrinks μ T L χ := by
  have earlier (x y : X) {m n : ℕ} (hm : m ≤ n) :
      L.l (T^[n] x) = L.l (T^[n] y) → L.l (T^[m] x) = L.l (T^[m] y) := by
    induction n, hm using Nat.le_induction with
    | base => exact id
    | succ n _ ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact fun he => ih (hback _ _ he)
  intro ε hε
  obtain ⟨r, hr, hrχ⟩ := exists_between (max_lt hχ (sub_lt_self χ hε))
  obtain ⟨hr₀, hr'⟩ := max_lt_iff.mp hr
  obtain ⟨K, C, hK, hKμ, hC, hc⟩ := h r hr₀ hrχ
  have hgap : max 0 ((χ - ε) / r) < 1 :=
    max_lt zero_lt_one ((div_lt_one hr₀).mpr hr')
  obtain ⟨u, hu, hu₁⟩ := exists_between hgap
  obtain ⟨hu₀, hu'⟩ := max_lt_iff.mp hu
  have hscale := rate_le_scale ((hasRate_const hC).mul (scale_rate (-(u * r))))
    (show 0 + -(u * r) < -χ + ε by linarith only [(div_lt_iff₀ hr₀).mp hu'])
  filter_upwards [ReturnWindow.ae_hit ht hK hKμ] with x hx
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (hx u 1 hu₀ hu₁), hscale]
    with n hn hs y he
  obtain ⟨m, hm, hmn, hmem⟩ := hn
  rw [one_mul] at hmn
  have hxy := earlier x y (Nat.cast_lt.mp hmn).le he.symm
  have hd := hc _ hmem _ hxy m
  have hi : Function.LeftInverse T.symm T := T.symm_apply_apply
  rw [hi.iterate m x, hi.iterate m y, dist_comm] at hd
  refine hd.trans_lt (lt_of_lt_of_le (mul_lt_mul_of_pos_left ?_ hC) hs)
  apply Real.exp_lt_exp.mpr
  linarith only [mul_lt_mul_of_pos_right hm hr₀]

end LedrappierYoung
