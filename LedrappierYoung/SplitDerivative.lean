import LedrappierYoung.SplitStep
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Three-block estimates from a derivative bound

On a convex domain the mean value inequality turns an operator norm
estimate into a bound on every chord. Each block loses at most `ε` in
the product norm. Solving the last two blocks costs at most `R * ε`
in the Lipschitz estimate for the residual.
-/

namespace LedrappierYoung

variable {S W U : Type} [NormedAddCommGroup S] [NormedAddCommGroup W]
    [NormedAddCommGroup U] [NormedSpace ℝ S] [NormedSpace ℝ W] [NormedSpace ℝ U]

/-- Linear estimates with room for an additive error of size `ε` times
the length of the chord. Only a left inverse is needed for the residual. -/
structure SplitMargins (A : S →L[ℝ] S) (D : W →L[ℝ] W) (H : U →L[ℝ] U)
    (B : (W × U) →L[ℝ] (W × U)) (r b a t κ R ε : ℝ) : Prop where
  nonneg : 0 ≤ ε
  fast : ‖A‖ + ε ≤ Real.exp (-r)
  middle : ‖D‖ + ε ≤ Real.exp (-a)
  lower : ∀ w, (Real.exp (-b) + ε) * ‖w‖ ≤ ‖D w‖
  slow : ∀ u, (Real.exp (-t) + ε) * ‖u‖ ≤ ‖H u‖
  leftInverse : Function.LeftInverse B (D.prodMap H)
  inverse : ‖B‖ ≤ R
  error : R * ε ≤ κ

variable {A : S →L[ℝ] S} {D : W →L[ℝ] W} {H : U →L[ℝ] U}
    {B : (W × U) →L[ℝ] (W × U)} {r b a t κ R ε : ℝ}
    {F : S × W × U → S × W × U} {K : Set (S × W × U)}

private theorem block_upper {v w : S} {d c : ℝ} (h : ‖A‖ + ε ≤ c)
    (hv : ‖v‖ ≤ d) (hw : ‖w - A v‖ ≤ ε * d) : ‖w‖ ≤ c * d := by
  calc
    _ ≤ ‖w - A v‖ + ‖A v‖ := norm_le_norm_sub_add _ _
    _ ≤ ε * d + ‖A‖ * d := add_le_add hw
      ((A.le_opNorm v).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _)))
    _ = (‖A‖ + ε) * d := by rw [add_mul, add_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right h ((norm_nonneg _).trans hv)

private theorem block_lower {v w : S} {d : ℝ} (hε : 0 ≤ ε)
    (h : ∀ z, (Real.exp (-b) + ε) * ‖z‖ ≤ ‖A z‖)
    (hv : d ≤ ‖v‖) (hw : ‖w - A v‖ ≤ ε * d) : ‖v‖ ≤ Real.exp b * ‖w‖ := by
  apply (inv_mul_le_iff₀ (Real.exp_pos b)).mp
  rw [← Real.exp_neg]
  have he := hw.trans (mul_le_mul_of_nonneg_left hv hε)
  linarith only [h v, norm_le_norm_add_norm_sub w (A v), he]

/-- A uniform bound on the nonlinear remainder of every chord suffices
even on a nonconvex domain. -/
theorem SplitStep.of_remainder (h : SplitMargins A D H B r b a t κ R ε)
    (he : ∀ x ∈ K, ∀ y ∈ K,
      ‖F x - F y - (A.prodMap (D.prodMap H)) (x - y)‖ ≤ ε * ‖x - y‖) :
    SplitStep F B K r b a t κ R := by
  have htail (x) (hx : x ∈ K) (y) (hy : y ∈ K) :
      ‖(F x).2 - (F y).2 - (D.prodMap H) (x.2 - y.2)‖ ≤ ε * ‖x - y‖ :=
    (norm_snd_le _).trans (he x hx y hy)
  refine ⟨?_, ?_, ?_, ?_, h.inverse, ?_⟩
  · intro x hx y hy
    rw [dist_eq_norm, dist_eq_norm]
    exact block_upper h.fast (norm_fst_le (x - y)) ((norm_fst_le _).trans (he x hx y hy))
  · intro x hx y hy
    rw [dist_eq_norm, dist_eq_norm]
    exact block_upper h.middle ((norm_fst_le _).trans (norm_snd_le (x - y)))
      ((norm_fst_le _).trans (htail x hx y hy))
  · intro x hx y hy hc
    rw [dist_eq_norm, dist_eq_norm] at hc ⊢
    exact block_lower h.nonneg h.lower hc ((norm_fst_le _).trans (htail x hx y hy))
  · intro x hx y hy hc
    rw [dist_eq_norm, dist_eq_norm] at hc ⊢
    exact block_lower h.nonneg h.slow hc ((norm_snd_le _).trans (htail x hx y hy))
  · intro x hx y hy
    rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_comm, ← map_sub, norm_sub_rev]
    have hid : B ((F x).2 - (F y).2) - (x.2 - y.2) =
        B ((F x).2 - (F y).2 - (D.prodMap H) (x.2 - y.2)) := by
      rw [map_sub B _ ((D.prodMap H) (x.2 - y.2)), h.leftInverse (x.2 - y.2)]
    rw [hid]
    refine (B.le_opNorm _).trans ((mul_le_mul_of_nonneg_left
      (htail x hx y hy) (norm_nonneg B)).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right h.inverse h.nonneg).trans h.error) (norm_nonneg _)

/-- A derivative uniformly within `ε` of the diagonal map gives all the
one-step estimates on a convex domain. -/
theorem SplitStep.of_fderiv (h : SplitMargins A D H B r b a t κ R ε)
    (hK : Convex ℝ K) (hF : ∀ x ∈ K, DifferentiableAt ℝ F x)
    (he : ∀ x ∈ K, ‖fderiv ℝ F x - A.prodMap (D.prodMap H)‖ ≤ ε) :
    SplitStep F B K r b a t κ R :=
  SplitStep.of_remainder h fun _ hx _ hy =>
    hK.norm_image_sub_le_of_norm_fderiv_le' hF he hy hx

/-- For a derivative with Hölder constant `M` relative to its value at
`z`, the radius `(ε / M) ^ (1 / α)` ensures the required derivative error. -/
theorem SplitStep.of_holder (h : SplitMargins A D H B r b a t κ R ε)
    (hK : Convex ℝ K) (hF : ∀ x ∈ K, DifferentiableAt ℝ F x) {z : S × W × U}
    (hz : HasFDerivAt F (A.prodMap (D.prodMap H)) z)
    {M α : ℝ} (hM : 0 < M) (hα : 0 < α)
    (hh : ∀ x ∈ K, ‖fderiv ℝ F x - fderiv ℝ F z‖ ≤ M * dist x z ^ α) :
    SplitStep F B (K ∩ Metric.closedBall z ((ε / M) ^ α⁻¹)) r b a t κ R := by
  refine SplitStep.of_fderiv h (hK.inter (convex_closedBall _ _)) (fun x hx => hF x hx.1) ?_
  intro x hx
  rw [← hz.fderiv]
  refine (hh x hx.1).trans ((mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow dist_nonneg (Metric.mem_closedBall.mp hx.2) hα.le) hM.le).trans_eq ?_)
  rw [Real.rpow_inv_rpow (div_nonneg h.nonneg hM.le) hα.ne', mul_div_cancel₀ _ hM.ne']

/-- Lower bounds for the last two blocks control the norm of any right
inverse of their product in the maximum norm. -/
theorem prodMap_inverse_norm {l m : ℝ} (hl : 0 < l) (hm : 0 < m)
    (hD : ∀ w, l * ‖w‖ ≤ ‖D w‖) (hH : ∀ u, m * ‖u‖ ≤ ‖H u‖)
    (hB : Function.RightInverse B (D.prodMap H)) :
    ‖B‖ ≤ max l⁻¹ m⁻¹ := by
  refine B.opNorm_le_bound (by positivity) fun z => ?_
  rw [Prod.norm_def (B z)]
  refine max_le ?_ ?_
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    apply (le_inv_mul_iff₀ hl).mpr
    refine (hD _).trans ?_
    exact (norm_fst_le ((D.prodMap H) (B z))).trans_eq (congrArg norm (hB z))
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    apply (le_inv_mul_iff₀ hm).mpr
    refine (hH _).trans ?_
    exact (norm_snd_le ((D.prodMap H) (B z))).trans_eq (congrArg norm (hB z))

/-- For invertible middle and slow blocks, the component lower bounds
supply the inverse estimate with no extra factor from the product. -/
theorem SplitMargins.of_equiv (d : W ≃L[ℝ] W) (e : U ≃L[ℝ] U)
    (hε : 0 ≤ ε) (ha : ‖A‖ + ε ≤ Real.exp (-r))
    (hd : ‖d.toContinuousLinearMap‖ + ε ≤ Real.exp (-a))
    (hl : ∀ w, (Real.exp (-b) + ε) * ‖w‖ ≤ ‖d w‖)
    (hs : ∀ u, (Real.exp (-t) + ε) * ‖u‖ ≤ ‖e u‖)
    (hR : max (Real.exp (-b) + ε)⁻¹ (Real.exp (-t) + ε)⁻¹ ≤ R) (hκ : R * ε ≤ κ) :
    SplitMargins A d.toContinuousLinearMap e.toContinuousLinearMap
      (d.symm.prodCongr e.symm).toContinuousLinearMap r b a t κ R ε := by
  refine ⟨hε, ha, hd, hl, hs, fun z => Prod.ext (d.symm_apply_apply z.1)
    (e.symm_apply_apply z.2), ?_, hκ⟩
  refine le_trans ?_ hR
  exact prodMap_inverse_norm (D := d.toContinuousLinearMap) (H := e.toContinuousLinearMap)
    (add_pos_of_pos_of_nonneg (Real.exp_pos _) hε) (add_pos_of_pos_of_nonneg (Real.exp_pos _) hε)
    hl hs fun z => Prod.ext (d.apply_symm_apply z.1) (e.apply_symm_apply z.2)

end LedrappierYoung
