import LedrappierYoung.MassRatio
import LedrappierYoung.Slack

/-!
# Two mass comparisons at one scale

The ambient cells J and D lie between two balls. Inside the coarse plaque
and on K, D contains the common word cell P and the transverse cell S
contains J. The two density bounds control the loss from restricting to K.
-/

open MeasureTheory Metric Set InvariantGraphs
open SmoothDynamics.ConditionalPlaques

namespace LedrappierYoung

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {L F : Label X} {x : X}

omit [MetricSpace X] in
private theorem on_fibre {s t : Set X} (h : ∀ᵐ y ∂law μ L.l x, L.l y = L.l x)
    (hs : ∀ y, L.l y = L.l x → y ∈ s → y ∈ t) :
    (law μ L.l x).real s ≤ (law μ L.l x).real t := by
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [h] with y hy
  exact hs y hy

theorem ball_sandwich {r s c d e : ℝ} {P D S : Block X}
    {K : Set X} {J : Block X}
    (hl : ∀ᵐ y ∂law μ L.l x, L.l y = L.l x)
    (hin : ball x r ⊆ J.cell x) (hsub : J.cell x ⊆ D.cell x) (hout : D.cell x ⊆ ball x s)
    (hp : ∀ y, L.l y = L.l x → y ∈ P.cell x → y ∈ K → y ∈ D.cell x)
    (hs : ∀ y, L.l y = L.l x → y ∈ J.cell x → y ∈ K → y ∈ S.cell x)
    (hdP : P.mass L.l μ x ≤ c * (law μ L.l x).real (P.cell x ∩ K))
    (hdJ : J.mass L.l μ x ≤ c * (law μ L.l x).real (J.cell x ∩ K))
    (hc : 0 ≤ c) (hc' : c * c ≤ e) (hcd : c * c * d ≤ e)
    (hlo : D.mass F.l μ x * (D.pair P).mass L.l μ x ≤ c * (D.mass L.l μ x * P.mass F.l μ x))
    (hhi : (S.pair D).mass L.l μ x ≤ c * (S.mass L.l μ x * D.mass F.l μ x))
    (hw : S.mass L.l μ x * P.mass F.l μ x ≤ d * P.mass L.l μ x) :
    (law μ F.l x).real (ball x r) * P.mass L.l μ x ≤
      e * ((law μ L.l x).real (ball x s) * P.mass F.l μ x) ∧
    (law μ L.l x).real (ball x r) * P.mass F.l μ x ≤
      e * ((law μ F.l x).real (ball x s) * P.mass L.l μ x) := by
  have hp' : P.mass L.l μ x ≤ c * (D.pair P).mass L.l μ x := by
    refine hdP.trans (mul_le_mul_of_nonneg_left ?_ hc)
    unfold Block.mass
    rw [Block.pair_cell]
    exact on_fibre hl fun y hy h => ⟨hp y hy h.1 h.2, h.1⟩
  have hs' : (law μ L.l x).real (ball x r) ≤ c * (S.pair D).mass L.l μ x := by
    refine (measureReal_mono hin).trans (hdJ.trans (mul_le_mul_of_nonneg_left ?_ hc))
    unfold Block.mass
    rw [Block.pair_cell]
    exact on_fibre hl fun y hy h => ⟨hs y hy h.1 h.2, hsub h.1⟩
  have hc₂ := mul_nonneg hc hc
  have he := hc₂.trans hc'
  constructor
  · calc
      _ ≤ D.mass F.l μ x * (c * (D.pair P).mass L.l μ x) :=
        mul_le_mul (measureReal_mono (hin.trans hsub)) hp'
          (Block.mass_nonneg _ _ _) (Block.mass_nonneg _ _ _)
      _ = c * (D.mass F.l μ x * (D.pair P).mass L.l μ x) := mul_left_comm _ _ _
      _ ≤ c * (c * (D.mass L.l μ x * P.mass F.l μ x)) := mul_le_mul_of_nonneg_left hlo hc
      _ = c * c * (D.mass L.l μ x * P.mass F.l μ x) := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul hc' (mul_le_mul_of_nonneg_right (measureReal_mono hout)
        (Block.mass_nonneg _ _ _)) (mul_nonneg (Block.mass_nonneg _ _ _) (Block.mass_nonneg _ _ _)) he
  · calc
      _ ≤ c * (c * (S.mass L.l μ x * D.mass F.l μ x)) * P.mass F.l μ x :=
        mul_le_mul_of_nonneg_right (hs'.trans (mul_le_mul_of_nonneg_left hhi hc))
          (Block.mass_nonneg _ _ _)
      _ = c * c * (S.mass L.l μ x * P.mass F.l μ x) * D.mass F.l μ x := by ring
      _ ≤ c * c * (d * P.mass L.l μ x) * D.mass F.l μ x :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hc₂) (Block.mass_nonneg _ _ _)
      _ = c * c * d * (D.mass F.l μ x * P.mass L.l μ x) := by ring
      _ ≤ _ := mul_le_mul hcd (mul_le_mul_of_nonneg_right (measureReal_mono hout)
        (Block.mass_nonneg _ _ _)) (mul_nonneg (Block.mass_nonneg _ _ _) (Block.mass_nonneg _ _ _)) he

end LedrappierYoung
