import LedrappierYoung.ChartConstruction
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Smooth moving charts based at the orbit itself

When the reference point is the centre, the origin represents the centre
at every time. In the same normalized coordinates that give the tube
estimates, the derivative preserves the horizontal space exactly.
-/

open MeasureTheory Metric Set

namespace LedrappierYoung

section

variable {S Z : Type} [NormedAddCommGroup S] [NormedAddCommGroup Z]
    [NormedSpace ℝ S] [NormedSpace ℝ Z]

private theorem framed_horizontal (P Q : S ≃L[ℝ] S) (R W : Z ≃L[ℝ] Z)
    {f : S × Z → S × Z} {A : S →L[ℝ] S} {B : Z →L[ℝ] Z}
    (h : HasFDerivAt f (A.prodMap B) 0) (s : S) :
    (fderiv ℝ (framedMap (P.prodCongr R) (Q.prodCongr W) f) 0 (s, 0)).2 = 0 := by
  have h₀ : HasFDerivAt f (A.prodMap B) ((P.prodCongr R).symm 0) := by
    rw [map_zero]
    exact h
  rw [(framed_hasFDerivAt (P.prodCongr R) (Q.prodCongr W) h₀).fderiv]
  change W (B (R.symm 0)) = 0
  rw [map_zero, map_zero, map_zero]

end

variable {X S W V : Type} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup S] [NormedAddCommGroup W] [NormedAddCommGroup V]
    [InnerProductSpace ℝ S] [InnerProductSpace ℝ W] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ S] [FiniteDimensional ℝ W] [FiniteDimensional ℝ V]
    {T : X ≃ X} {U Y : Set X} {A P : X → S ≃L[ℝ] S}
    {D Q : X → W ≃L[ℝ] W} {H R : X → V ≃L[ℝ] V} {J r : X → ℝ}
    {c b σ ξ χ l ν δ η ε α K M : ℝ}

local notation "E" => S × W × V

variable {d : X → Set X} {p : X → X → S × W × V} {f : X → S × W × V → S × W × V}
    [MetricSpace X] [MeasurableSpace S] [MeasurableSpace W] [MeasurableSpace V]
    [BorelSpace S] [BorelSpace W] [BorelSpace V] {C : X → ℝ} {B θ g : ℝ}

set_option maxHeartbeats 800000 in
/-- Normalize the three blocks along each regular orbit, retaining the
chart change at time zero for the identification of tangent spaces. -/
theorem RawCharts.construct_smooth_domains [IsFiniteMeasure μ] {Hcost : X → ℝ}
    (G : RawCharts T U d p f D H C B θ)
    (F : VariableDerivative T U f A D H Hcost M α)
    (ht : MeasurePreserving T μ μ) (hi : MeasurePreserving T.symm μ μ)
    (hu : MeasurableSet U) (hf : ∀ᵐ x ∂μ, x ∈ U) (hv : ∀ x, T x ∈ U ↔ x ∈ U)
    (GS : BlockGrowth T U A c σ K) (GW : BlockGrowth T U D (-χ) 0 K)
    (GV : BlockGrowth T U H b ξ K) (hfast : c + σ < -l) (hslow : -ν < b - ξ)
    (hd : 0 < δ) (he : 0 < ε) (hl : θ < η)
    (hsmooth : ∀ x ∈ U, ∀ v ∈ closedBall (0 : E) 1, ContDiffAt ℝ 1 (f x) v) :
    ∃ (Y : Set X) (r : X → ℝ), Y ⊆ U ∧ MeasurableSet Y ∧ (∀ᵐ x ∂μ, x ∈ Y) ∧
      (∀ x, T x ∈ Y ↔ x ∈ Y) ∧ Measurable r ∧ (∀ x, 0 < r x) ∧ (∀ x, r x ≤ 1) ∧
      (∀ x ∈ Y, Hcost x * r x ≤ 1) ∧
      (∀ x, |Real.log (r (T x)) - Real.log (r x)| ≤ η / 2) ∧
      (∀ x ∈ Y, Follows T d p r x x) ∧
      ∃ L : MovingChart X S W V,
        (∀ g ≥ 0, L.Atlas T Y Eq g η B (fun x => 4 / r x ^ 2 * C x)) ∧
        L.DerivativeBlocks Y l χ ν δ ε ∧
        (∀ x ∈ Y, ∀ n : ℕ, let y := T.symm^[n] x
          ∀ a ∈ d y, ‖p y a‖ ≤ (r y)^2 / 4 → a ∈ L.domain x n) ∧
        (∀ x ∈ Y, L.domain x 0 ⊆ d x) ∧
        ∀ x ∈ Y, (∀ g ≥ 0, ∀ n, ContDiffOn ℝ 1 (L.F x n)
          (ball (L.centre T x n) (scale (-g) n))) ∧
          (∀ n (s : S), (fderiv ℝ (L.F x n) (L.centre T x n) (s, 0)).2 = 0) ∧
          L.centre T x 0 = 0 ∧
          ∃ e : (S × W × V) ≃L[ℝ] (S × W × V), (∀ y, L.read x 0 y = e (p x y)) ∧
            (∀ s : S, (e.symm (s, 0)).2 = 0) := by
  obtain ⟨t, ht₀, h⟩ := exists_between (lt_min (half_pos hd)
    (lt_min (half_pos (sub_pos.mpr hl))
      (lt_min (half_pos (sub_pos.mpr hfast)) (half_pos (sub_pos.mpr hslow)))))
  simp only [lt_min_iff] at h
  obtain ⟨Y, J, r, P, Q, R, hY, L, hcost, herr, hP, hQ, hR⟩ :=
    normal_blocks_variable F.cost ht hi hu hf hv GS GW GV ht₀ ht₀ F.size F.exponent he
  have hself (x : X) (hx : x ∈ Y) : Follows T d p r x x :=
    L.follows_self (fun _ hy => G.origin _ (hY hy)) hx
  have hz : MapsTo (id : X → X) Y Y := fun _ hx => hx
  let N := normalChart T id d p f D H P Q R
  refine ⟨Y, r, hY, L.patch, L.full, L.invariant, L.measurable, L.pos, L.small, hcost,
    fun x => (L.slow x).trans (by linarith [G.loss]), hself, N, ?_, ?_, ?_,
    fun _ _ _ ha => ha.1, ?_⟩
  · intro g hg
    exact (G.atlas (pairs := Eq) hY L hP hQ hR ht₀.le hg L.patch measurable_id hz hself
      (fun _ _ _ _ eq => eq)).increase (by linarith)
  · exact F.blocks hY L herr hP hQ hR (by linarith) (by linarith) (by linarith) hz
  · intro x hx n y a ha ha'
    refine ⟨ha, ?_⟩
    rw [Set.mem_ofPred_eq, mem_closedBall, dist_zero_right]
    exact (normalized_unit L hP hQ hR (L.mem hx n) ha').trans (by norm_num)
  intro x hx
  let J₀ := jointFrame P Q R
  have hzero (n : ℕ) : N.centre T x n = 0 := by
    let y := T.symm^[n] x
    change J₀ y (p y y) = 0
    rw [(G.origin y (hY (L.mem hx n))).2, map_zero]
  refine ⟨?_, ?_, hzero 0, J₀ x, fun _ => rfl, ?_⟩
  · intro g hg n z hz'
    let y := T.symm^[n] x
    have hy : y ∈ Y := L.mem hx n
    have hI : ‖(J₀ y).symm.toContinuousLinearMap‖ ≤ 1 :=
      (prodCongr3_symm_norm_le (hP.inverse y hy) (hQ.inverse y hy)
        (hR.inverse y hy)).trans (by linarith [L.small y])
    have hrad : scale (-g) n ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (neg_nonpos.mpr hg))
    rw [hzero n, mem_ball, dist_zero_right] at hz'
    have hin : (J₀ y).symm z ∈ closedBall (0 : E) 1 := by
      rw [mem_closedBall, dist_zero_right]
      exact ((J₀ y).symm.toContinuousLinearMap.le_opNorm z).trans
        ((mul_le_of_le_one_left (norm_nonneg _) hI).trans (hz'.le.trans hrad))
    have hinner := (hsmooth y (hY hy) _ hin).comp z (J₀ y).symm.contDiff.contDiffAt
    exact ((J₀ (T.symm y)).contDiff.contDiffAt.comp z hinner).contDiffWithinAt
  · intro n s
    rw [hzero n]
    let y := T.symm^[n] x
    exact framed_horizontal (P y) (P (T.symm y)) ((Q y).prodCongr (R y))
      ((Q (T.symm y)).prodCongr (R (T.symm y))) (F.linear y (hY (L.mem hx n))) s
  · intro s
    change ((Q x).prodCongr (R x)).symm 0 = 0
    exact map_zero _

end LedrappierYoung
