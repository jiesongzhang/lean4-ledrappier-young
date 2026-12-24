import LedrappierYoung.ContractingFrame
import LedrappierYoung.AmbientCharts

/-!
# Contracting balls in the ambient metric

At each step the next coordinate lies in the covered ball. The chart
identity then determines the actual next point. The nearby orbit need not
meet the regular set.
-/

open MeasureTheory Metric Set Filter
open scoped Topology

namespace LedrappierYoung

variable {X V : Type} [MetricSpace X] [MeasurableSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
    {μ : Measure X} {ρ : X → ℝ} {T : X ≃ X} {D : X → Set X}
    {p : X → X → V} {f : X → V → V} {L P : X → V ≃L[ℝ] V}
    {B M α c δ η ε u : ℝ} {U Y : Set X}

theorem AmbientCharts.contracting_ball (A : AmbientCharts T univ D p f B)
    (F : AmbientDerivative univ f (fun x => (L x).toContinuousLinearMap) M α)
    (hu : 0 < u) (hball : ∀ x, closedBall x u ⊆ D x)
    (H : BlockFrame T U L P c δ)
    (S : RegularScale μ T Y (fun x => frameCost (P x)) ρ M α ε η)
    (hY : Y ⊆ U) (hη : 0 < η) (he : 0 < ε) (hs : ε + Real.exp (c+δ) ≤ Real.exp (-η))
    {x : X} (hx : x ∈ Y) :
    ∃ r : ℝ, 0 < r ∧ ∀ y ∈ ball x r, ∀ n : ℕ,
      dist (T.symm^[n] x) (T.symm^[n] y) ≤ B * (ρ x * Real.exp (-η) ^ n) := by
  have hzero (z : X) : f z 0 = 0 := by
    obtain ⟨hz, h₁⟩ := A.origin z (mem_univ _)
    obtain ⟨hw, h₂⟩ := A.origin (T.symm z) (mem_univ _)
    have heq := (A.step z (mem_univ _) z hz _ hw).mpr rfl
    rwa [h₁, h₂] at heq
  have hB := zero_lt_one.trans_le A.size
  have hpos := mul_pos (frameCost_pos (P x)) hB
  have hρ (n : ℕ) : ρ x * Real.exp (-η) ^ n ≤ ρ (T.symm^[n] x) := by
    rw [← Real.exp_nat_mul]
    exact S.past _ _
  refine ⟨min u (ρ x / (frameCost (P x) * B)), lt_min hu (div_pos (S.pos _) hpos), ?_⟩
  intro y hy
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp (mem_ball.mp hy)
  have hy₀ : y ∈ D x := hball x (mem_closedBall.mpr h₁.le)
  have hstart : ‖P x (p x y)‖ ≤ ρ x := by
    obtain ⟨hu₀, hpx⟩ := A.origin x (mem_univ _)
    have h := A.read x (mem_univ _) y hy₀ x hu₀
    rw [hpx, dist_zero_right] at h
    refine ((P x).toContinuousLinearMap.le_of_opNorm_le (norm_le_frameCost _) _).trans
      ((mul_le_mul_of_nonneg_left h (frameCost_pos _).le).trans ?_)
    rw [← mul_assoc]
    exact (le_div_iff₀' hpos).mp h₂.le
  let z (n : ℕ) := T.symm^[n] x
  let w (n : ℕ) := T.symm^[n] y
  have orbit (n : ℕ) : w n ∈ D (z n) ∧
      ‖P (z n) (p (z n) (w n))‖ ≤ ρ x * Real.exp (-η) ^ n := by
    induction n with
    | zero =>
      rw [pow_zero, mul_one]
      exact ⟨hy₀, hstart⟩
    | succ n ih =>
      let v := f (z n) (p (z n) (w n))
      have hz : z (n+1) = T.symm (z n) := Function.iterate_succ_apply' _ _ _
      have hw : w (n+1) = T.symm (w n) := Function.iterate_succ_apply' _ _ _
      have hv : ‖P (z (n+1)) v‖ ≤ ρ x * Real.exp (-η) ^ (n+1) := by
        rw [hz]
        refine (H.contract F hzero S hY hη he hs (S.mem hx n) _ (ih.2.trans (hρ n))).trans ?_
        refine (mul_le_mul_of_nonneg_left ih.2 (Real.exp_pos _).le).trans_eq ?_
        ring
      have hsmall : v ∈ closedBall (0 : V) 3 := by
        rw [mem_closedBall, dist_zero_right]
        exact (H.dominates (hY (S.mem hx (n+1))) v).trans
          (hv.trans ((hρ (n+1)).trans ((S.small _).trans (by norm_num))))
      obtain ⟨b, hb, hpb⟩ := A.covers (z (n+1)) (mem_univ _) hsmall
      have hwb : w (n+1) = b := by
        rw [hw]
        rw [hz] at hb hpb
        exact (A.step _ (mem_univ _) _ ih.1 _ hb).mp hpb.symm
      rw [hwb, hpb]
      exact ⟨hb, hv⟩
  intro n
  obtain ⟨hz, hpz⟩ := A.origin (z n) (mem_univ _)
  obtain ⟨hw, hv⟩ := orbit n
  have h := A.write _ (mem_univ _) _ hz _ hw
  rw [hpz, dist_zero_left] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    ((H.dominates (hY (S.mem hx n)) _).trans hv) hB.le)

end LedrappierYoung
