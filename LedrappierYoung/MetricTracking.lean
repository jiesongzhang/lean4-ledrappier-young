import LedrappierYoung.AmbientCharts
import LedrappierYoung.LocalGeometry

/-!
# A tracking test in the original metric

If the inverse change of coordinates costs at most 1/r, the ambient
distance threshold r³/(4B) implies the raw coordinate threshold r²/4.
A constant factor accommodates the size of the ambient chart domains.
-/

open MeasureTheory Metric Set

namespace LedrappierYoung

variable {X : Type} [MetricSpace X] [MeasurableSpace X] {T : X ≃ X}
    {U Y : Set X} {r : X → ℝ} {B u ζ : ℝ}

noncomputable def metricRadius (u B : ℝ) (r : X → ℝ) (x : X) :=
  u * r x ^ 3 / (4 * B)

omit [MetricSpace X] in
theorem metricRadius_bounds (hb : 1 ≤ B) (hu : 0 < u)
    (hm : Measurable r) (hp : ∀ x, 0 < r x) (hr : ∀ x, r x ≤ 1)
    (hl : ∀ x, |Real.log (r (T x)) - Real.log (r x)| ≤ ζ / 3) :
    Measurable (metricRadius u B r) ∧ (∀ x, 0 < metricRadius u B r x) ∧
    (∀ x, metricRadius u B r x ≤ u) ∧
    ∀ x, |Real.log (metricRadius u B r (T x)) - Real.log (metricRadius u B r x)| ≤ ζ := by
  have hB := zero_lt_one.trans_le hb
  unfold metricRadius
  refine ⟨(measurable_const.mul (hm.pow_const 3)).div_const _, fun x => ?_, fun x => ?_, ?_⟩
  · have := hp x
    positivity
  · apply (div_le_iff₀ (by positivity : 0 < 4 * B)).mpr
    exact mul_le_mul_of_nonneg_left ((pow_le_one₀ (hp x).le (hr x)).trans
      (by linarith : (1 : ℝ) ≤ 4 * B)) hu.le
  intro x
  have he (y) : Real.log (u * r y ^ 3 / (4 * B)) =
      Real.log u + 3 * Real.log (r y) - Real.log (4 * B) := by
    have := hp y
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul hu.ne' (by positivity),
      Real.log_pow]
    norm_num
  rw [he, he, sub_sub_sub_cancel_right, add_sub_add_left_eq_sub, ← mul_sub, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  linarith only [hl x]

variable {S W Z V : Type} [NormedAddCommGroup V] [MeasurableSpace V] [NormedSpace ℝ V]
    [NormedAddCommGroup S] [NormedAddCommGroup W] [NormedAddCommGroup Z]
    [NormedSpace ℝ S] [NormedSpace ℝ W] [NormedSpace ℝ Z]
    {d : X → Set X} {p : X → X → V} {f : X → V → V} {G : X → V →L[ℝ] S × W × Z}

theorem AmbientCharts.follows_at (H : AmbientCharts T U d p f B)
    (hball : ∀ x ∈ U, closedBall x u ⊆ d x) (hs : u ≤ 1)
    (hY : Y ⊆ U)
    (hp : ∀ x, 0 < r x) (hc : ∀ x ∈ Y, max 1 ‖G x‖ * r x ≤ 1)
    (hr : ∀ x, metricRadius u B r x ≤ u)
    {y a : X} (hy : y ∈ Y) (hd : dist a y ≤ metricRadius u B r y) :
    a ∈ d y ∧ ‖G y (p y a)‖ ≤ (r y)^2 / 4 := by
  have ha : a ∈ d y := hball y (hY hy) (mem_closedBall.mpr (hd.trans (hr y)))
  refine ⟨ha, ?_⟩
  have hv := H.read y (hY hy) a ha y (H.origin y (hY hy)).1
  rw [(H.origin y (hY hy)).2, dist_zero_right] at hv
  have hB := zero_lt_one.trans_le H.size
  have h₁ : ‖p y a‖ ≤ r y ^ 3 / 4 := by
    refine hv.trans ((mul_le_mul_of_nonneg_left hd hB.le).trans ?_)
    rw [metricRadius, show B * (u * r y ^ 3 / (4 * B)) = u * (r y ^ 3 / 4) by field_simp]
    exact mul_le_of_le_one_left (by have := hp y; positivity) hs
  have h₂ := (mul_le_mul_of_nonneg_right (le_max_right 1 ‖G y‖) (hp y).le).trans (hc y hy)
  calc
    _ ≤ ‖G y‖ * ‖p y a‖ := (G y).le_opNorm _
    _ ≤ ‖G y‖ * (r y ^ 3 / 4) := mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)
    _ = ‖G y‖ * r y * (r y ^ 2 / 4) := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) h₂

theorem AmbientCharts.follows_of_tracks (H : AmbientCharts T U d p f B)
    (hball : ∀ x ∈ U, closedBall x u ⊆ d x) (hs : u ≤ 1)
    (hY : Y ⊆ U) (hi : ∀ x, T x ∈ Y ↔ x ∈ Y)
    (hp : ∀ x, 0 < r x) (hc : ∀ x ∈ Y, max 1 ‖G x‖ * r x ≤ 1)
    (hr : ∀ x, metricRadius u B r x ≤ u)
    {z x : X} (hz : z ∈ Y) (ht : Recurrent.Tracks T (metricRadius u B r) z x) :
    Follows T d (fun y a => G y (p y a)) r z x := by
  have hprev : MapsTo T.symm Y Y := by
    intro y hy
    rwa [← hi, T.apply_symm_apply]
  intro n y
  have hy : y ∈ Y := hprev.iterate n hz
  let a := T.symm^[n] x
  have hd : dist a y ≤ metricRadius u B r y := (dist_comm a y).le.trans (ht n)
  exact H.follows_at hball hs hY hp hc hr hy hd

end LedrappierYoung
