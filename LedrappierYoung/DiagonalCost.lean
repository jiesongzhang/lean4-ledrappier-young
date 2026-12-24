import LedrappierYoung.InverseCost
import LedrappierYoung.NormalBlocks

/-!
# The cost of passing to three invariant blocks

The block map and its inverse inherit their bounds from the individual
blocks in the maximum norm. Composing with the ambient dynamics in each
direction bounds the ratio of consecutive inverse coordinate norms.
-/

namespace LedrappierYoung

variable {X V S W Z : Type} [MeasurableSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [MeasurableSpace S] [BorelSpace S]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W] [BorelSpace W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
    [FiniteDimensional ℝ W] [FiniteDimensional ℝ Z]
    {T : X ≃ X} {U : Set X} {A : X → S ≃L[ℝ] S} {D : X → W ≃L[ℝ] W}
    {H : X → Z ≃L[ℝ] Z} {c σ χ b ξ K : ℝ}

/-- The inverse coordinate map has measurable cost with logarithmic
jumps bounded by `log (K * K)` along the invariant set. -/
theorem diagonal_cost {G : X → V →L[ℝ] S × W × Z} {L : X → S × W × Z →L[ℝ] V}
    {B R : X → V →L[ℝ] V}
    (hm : Measurable fun p : X × V => G p.1 p.2)
    (hinv : ∀ x ∈ U, Function.LeftInverse (G x) (L x) ∧ Function.RightInverse (G x) (L x))
    (hu : ∀ x, T x ∈ U ↔ x ∈ U)
    (hB : ∀ x ∈ U, Function.LeftInverse (R x) (B x) ∧ Function.RightInverse (R x) (B x))
    (hb : ∀ x ∈ U, ‖B x‖ ≤ K ∧ ‖R x‖ ≤ K)
    (hdiag : ∀ x ∈ U, ∀ p, G (T.symm x) (B x (L x p)) = (A x p.1, D x p.2.1, H x p.2.2))
    (GS : BlockGrowth T U A c σ K) (GW : BlockGrowth T U D (-χ) 0 K)
    (GV : BlockGrowth T U H b ξ K) : ChartCost T U (fun x => max 1 ‖G x‖) := by
  let step (x : X) := (A x).prodCongr ((D x).prodCongr (H x))
  have hd (x : X) (hx : x ∈ U) (p : S × W × Z) :
      G (T.symm x) (B x (L x p)) = step x p := hdiag x hx p
  have hprev (x : X) (hx : x ∈ U) : T.symm x ∈ U := by
    rwa [← hu, T.apply_symm_apply]
  have hi (x : X) (hx : x ∈ U) (p : S × W × Z) :
      G x (R x (L (T.symm x) p)) = (step x).symm p := by
    apply (step x).injective
    rw [← hd x hx, (hinv x hx).2 _, (hB x hx).2 _, (hinv _ (hprev x hx)).1 _,
      ContinuousLinearEquiv.apply_symm_apply]
  have hf (x : X) (hx : x ∈ U) (v : V) :
      ‖G (T.symm x) v‖ ≤ K * K * ‖G x‖ * ‖v‖ := by
    refine map_cost (A := B x) GS.size (hinv x hx).2 ?_ (R x) (hB x hx).2 (hb x hx).2 v
    intro p
    rw [hd x hx]
    exact (step x).toContinuousLinearMap.le_of_opNorm_le
      (prodCongr3_norm_le (GS.bound x hx) (GW.bound x hx) (GV.bound x hx)) p
  have hr (x : X) (hx : x ∈ U) (v : V) :
      ‖G x v‖ ≤ K * K * ‖G (T.symm x)‖ * ‖v‖ := by
    refine map_cost (A := R x) GS.size (hinv _ (hprev x hx)).2 ?_
      (B x) (hB x hx).1.rightInverse (hb x hx).1 v
    intro p
    rw [hi x hx]
    exact (step x).symm.toContinuousLinearMap.le_of_opNorm_le
      (prodCongr3_symm_norm_le (GS.inverse x hx) (GW.inverse x hx) (GV.inverse x hx)) p
  obtain ⟨h, hj⟩ := inverse_cost hm (one_le_mul_of_one_le_of_one_le GS.size GS.size) hf hr
  exact ⟨h, fun _ => le_max_left _ _, Real.log (K * K), hj⟩

end LedrappierYoung
