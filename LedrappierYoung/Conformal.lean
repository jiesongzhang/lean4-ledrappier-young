import LedrappierYoung.FastDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# A conformal derivative on the unstable directions

Embed a compact metric system isometrically in a real normed space, and suppose
its dynamics are the restriction of a C¹ map. The derivative expands conformally
on a family of subspaces. The geometric input is uniform tangency of chords in
the backward-close plaques to these subspaces. The ambient derivative can act
arbitrarily on the other directions.

The mean value inequality gives a one-step log-ratio bound after shrinking the
plaque scale. Compactness makes the derivative uniformly continuous on the
union of the joining segments, so no Hölder regularity is required.

For a proper fast direction, only chords inside the fastest tube are tested.
Here the scale of the given tower is fixed. A uniform lower bound on secant
and derivative expansion allows taking logarithms on the entire tube.
-/

open MeasureTheory Filter Set Metric ErgodicTheory.Entropy
open scoped Topology

namespace InvariantGraphs.Nonuniform

variable {X : Type} [MetricSpace X] {T : X ≃ X} {φ : X → ℝ}
    {ε : ℝ} {ω : ℝ → ℝ} {x : X} {R : X → X → Prop}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : X → E} {F : E → E} {U : X → Submodule ℝ E} {B c : ℝ}

private theorem log_upper {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : b ≤ a) :
    Real.log a - Real.log b ≤ a - b := by
  have ha' := zero_lt_one.trans_le ha
  have hb' := zero_lt_one.trans_le hb
  rw [← Real.log_div ha'.ne' hb'.ne']
  apply (Real.log_le_sub_one_of_pos (div_pos ha' hb')).trans
  rw [sub_le_iff_le_add, div_le_iff₀ hb']
  nlinarith [(mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hb))]

private theorem log_control {a p v : ℝ} (hp : v < p) (hv : 0 ≤ v)
    (he : |a - Real.exp p| ≤ v) : |Real.log a - p| ≤ v := by
  have ha : 1 ≤ a := by linarith [(abs_le.mp he).1, Real.add_one_le_exp p]
  have hb := Real.one_le_exp_iff.mpr (hv.trans hp.le)
  rw [← Real.log_exp p]
  rcases le_total (Real.exp p) a with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (zero_lt_one.trans_le hb) h))]
    exact (log_upper ha hb h).trans (abs_le.mp he).2
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
      (Real.log_le_log (zero_lt_one.trans_le ha) h))]
    exact (log_upper hb ha h).trans (by linarith [(abs_le.mp he).1])

private theorem linear_error {A : E →L[ℝ] E} {v w u : E} {p t : ℝ}
    (hA : ‖A‖ ≤ B) (hp : Real.exp p ≤ B) (hconf : ‖A u‖ = Real.exp p * ‖u‖)
    (htan : ‖v - u‖ ≤ t * ‖v‖) (hrem : ‖w - A v‖ ≤ t * ‖v‖) :
    |‖w‖ - Real.exp p * ‖v‖| ≤ (1 + 2 * B) * t * ‖v‖ := by
  have hB := (Real.exp_pos _).le.trans hp
  have ha := (abs_norm_sub_norm_le w (A v)).trans hrem
  have hb := abs_norm_sub_norm_le (A v) (A u)
  rw [← map_sub] at hb
  have hb' := hb.trans ((A.le_of_opNorm_le hA _).trans (mul_le_mul_of_nonneg_left htan hB))
  have hc : |‖A u‖ - Real.exp p * ‖v‖| ≤ B * (t * ‖v‖) := by
    rw [hconf, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _), abs_sub_comm]
    exact (mul_le_mul_of_nonneg_right hp (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left ((abs_norm_sub_norm_le v u).trans htan) hB)
  apply (abs_sub_le _ ‖A v‖ _).trans
  apply (add_le_add ha ((abs_sub_le _ ‖A u‖ _).trans (add_le_add hb' hc))).trans
  exact le_of_eq (by ring)

/-- Differentiable ambient dynamics with conformal derivative on a chosen
subspace at each center. Chords in the backward-close plaque approach the
subspace at the given relative error. The same modulus controls variation of
the derivative on each joining segment. -/
structure PairConformalAt (R : X → X → Prop) (φ : X → ℝ) (ω : ℝ → ℝ)
    (ι : X → E) (F : E → E) (U : X → Submodule ℝ E) (B : ℝ) (x : X) : Prop where
  bound : ‖fderiv ℝ F (ι x)‖ ≤ B
  scale : Real.exp (φ x) ≤ B
  conformal : ∀ u ∈ U x, ‖fderiv ℝ F (ι x) u‖ = Real.exp (φ x) * ‖u‖
  tangent : ∀ y, R x y → x ≠ y → ∃ u ∈ U x,
    ‖ι y - ι x - u‖ ≤ ω (dist x y) * dist x y
  regular : ∀ y, R x y → x ≠ y → ∀ z ∈ segment ℝ (ι x) (ι y),
    DifferentiableAt ℝ F z ∧ ‖fderiv ℝ F z - fderiv ℝ F (ι x)‖ ≤ ω (dist x y)

/-- Specialization to an entire backward-close plaque. -/
abbrev ConformalAt (T : X ≃ X) (ε : ℝ) (φ : X → ℝ) (ω : ℝ → ℝ)
    (ι : X → E) (F : E → E) (U : X → Submodule ℝ E) (B : ℝ) (x : X) :=
  PairConformalAt (fun x y => y ∈ plaque T ε x) φ ω ι F U B x

/-- Mean-value comparison with the conformal linear model along a pair. -/
theorem PairConformalAt.ratio (H : PairConformalAt R φ ω ι F U B x)
    (hι : Isometry ι) (hF : ∀ z, F (ι z) = ι (T z)) {y : X} (hy' : R x y) (hxy : x ≠ y) :
    |dist (T x) (T y) / dist x y - Real.exp (φ x)| ≤ (1 + 2 * B) * ω (dist x y) := by
  have hd := dist_pos.mpr hxy
  obtain ⟨u, hu, htan⟩ := H.tangent y hy' hxy
  have hrem := (convex_segment (ι x) (ι y)).norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz => (H.regular y hy' hxy z hz).1) (fun z hz => (H.regular y hy' hxy z hz).2)
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  have he (a b : X) : ‖ι b - ι a‖ = dist a b := by
    rw [← dist_eq_norm, hι.dist_eq, dist_comm]
  have htan' : ‖ι y - ι x - u‖ ≤ ω (dist x y) * ‖ι y - ι x‖ := by
    rwa [he x y]
  have h := linear_error H.bound H.scale (H.conformal u hu) htan' hrem
  rw [hF, hF, he, he] at h
  rw [div_sub' hd.ne', abs_div, abs_of_pos hd, div_le_iff₀ hd]
  rw [mul_comm (dist x y) (Real.exp (φ x))]
  exact h

/-- Mean-value comparison with the conformal linear model along the plaque. -/
theorem ConformalAt.logRatio (H : ConformalAt T ε φ ω ι F U B x)
    (hι : Isometry ι) (hF : ∀ z, F (ι z) = ι (T z)) (hω : Modulus ω)
    {δ : ℝ} (hδ : δ ≤ ε) (hgap : (1 + 2 * B) * ω δ < φ x) :
    LogRatio T δ φ (fun t => (1 + 2 * B) * ω t) x := by
  intro y hy hxy
  have hy' : y ∈ plaque T ε x := fun k => (hy k).trans_le hδ
  have hd := dist_pos.mpr hxy
  have hd' : dist x y < δ := hy 0
  have hB : 0 ≤ 1 + 2 * B := by linarith [H.bound, norm_nonneg (fderiv ℝ F (ι x))]
  apply log_control ((mul_le_mul_of_nonneg_left
    (hω.mono hd (hd.trans hd') hd'.le) hB).trans_lt hgap) (mul_nonneg hB (hω.nonneg _ hd))
  exact H.ratio hι hF hy' hxy

/-- A compact set containing all chords, also in infinite-dimensional spaces. -/
private theorem compact_segments [CompactSpace X] (hι : Isometry ι) :
    ∃ S : Set E, IsCompact S ∧ ∀ x y, segment ℝ (ι x) (ι y) ⊆ S := by
  let f (p : (X × X) × ℝ) := (1 - p.2) • ι p.1.1 + p.2 • ι p.1.2
  have hf : Continuous f := by
    have hi := hι.continuous
    unfold f
    fun_prop
  refine ⟨_, (isCompact_univ.prod (isCompact_Icc (a := 0) (b := 1))).image hf, ?_⟩
  intro x y
  rw [segment_eq_image]
  rintro z ⟨t, ht, rfl⟩
  exact ⟨((x, y), t), ⟨mem_univ _, ht⟩, rfl⟩

omit [NormedSpace ℝ E] in
/-- The oscillation of a continuous function at scale `t` on a compact set. -/
private theorem compact_modulus {G : Type*} [NormedAddCommGroup G]
    {A : E → G} {S : Set E} (hS : IsCompact S) (hA : ContinuousOn A S) :
    ∃ v : ℝ → ℝ, Modulus v ∧ ∀ a ∈ S, ∀ b ∈ S, ∀ t, dist a b ≤ t → ‖A a - A b‖ ≤ v t := by
  let R (t : ℝ) := {w : ℝ | w = 0 ∨
    ∃ a ∈ S, ∃ b ∈ S, dist a b ≤ t ∧ w = ‖A a - A b‖}
  have h0 (t : ℝ) : (0 : ℝ) ∈ R t := Or.inl rfl
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn hA
  have hb (t : ℝ) : BddAbove (R t) := by
    refine ⟨max 0 (M+M), ?_⟩
    rintro w (rfl | ⟨a, ha, b, hb, _, rfl⟩)
    · exact le_max_left _ _
    · exact ((norm_sub_le _ _).trans (add_le_add (hM a ha) (hM b hb))).trans (le_max_right _ _)
  refine ⟨fun t => sSup (R t), ⟨fun t _ => le_csSup (hb t) (h0 t), ?_, ?_⟩,
    fun a ha b hb' t hd => le_csSup (hb t) (Or.inr ⟨a, ha, b, hb', hd, rfl⟩)⟩
  · intro t _ t' _ htt'
    apply csSup_le ⟨0, h0 t⟩
    rintro w (rfl | ⟨a, ha, b, hb', hd, rfl⟩)
    · exact le_csSup (hb _) (h0 _)
    · exact le_csSup (hb _) (Or.inr ⟨a, ha, b, hb', hd.trans htt', rfl⟩)
  · apply tendsto_order.mpr
    constructor
    · exact fun t ht => Eventually.of_forall fun r => ht.trans_le (le_csSup (hb r) (h0 r))
    · intro t ht
      obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp
        (hS.uniformContinuousOn_of_continuous hA) (t/2) (half_pos ht)
      filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
      apply lt_of_le_of_lt _ (half_lt_self ht)
      apply csSup_le ⟨0, h0 r⟩
      rintro w (rfl | ⟨a, ha, b, hb', hd, rfl⟩)
      · exact (half_pos ht).le
      · rw [← dist_eq_norm]
        exact (hclose a ha b hb' (hd.trans_lt hr.2)).le

/-- Relative error of approximation by a vector in the assigned direction. -/
def PairTangentChords (R : X → X → Prop) (ι : X → E) (U : X → Submodule ℝ E)
    (ω : ℝ → ℝ) (x : X) : Prop :=
  ∀ y, R x y → x ≠ y → ∃ u ∈ U x,
    ‖ι y - ι x - u‖ ≤ ω (dist x y) * dist x y

/-- Tangency on the whole backward-close plaque. -/
abbrev TangentChords (T : X ≃ X) (ε : ℝ) (ι : X → E) (U : X → Submodule ℝ E)
    (ω : ℝ → ℝ) (x : X) :=
  PairTangentChords (fun x y => y ∈ plaque T ε x) ι U ω x

/-- The ambient C¹ hypothesis supplies a common linearization error and a
uniform norm bound, independent of the center. -/
theorem pair_conformal_bounds [CompactSpace X] (hι : Isometry ι)
    (hF : ContDiff ℝ 1 F) (hω : Modulus ω) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ v : ℝ → ℝ, Modulus v ∧ ∀ x : X, U x ≠ ⊥ →
      (∀ u ∈ U x, ‖fderiv ℝ F (ι x) u‖ = Real.exp (φ x) * ‖u‖) →
      PairTangentChords R ι U ω x → PairConformalAt R φ v ι F U B x := by
  obtain ⟨S, hS, hseg⟩ := compact_segments hι
  have hs (x : X) : ι x ∈ S := hseg x x (left_mem_segment ℝ _ _)
  have hder := (hF.continuous_fderiv one_ne_zero).continuousOn (s := S)
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn hder
  obtain ⟨v, hv, hmod⟩ := compact_modulus hS hder
  refine ⟨max 0 B, le_max_left _ _, fun t => ω t + v t,
    ⟨fun t ht => add_nonneg (hω.nonneg t ht) (hv.nonneg t ht),
      fun _ ha _ hb h => add_le_add (hω.mono ha hb h) (hv.mono ha hb h),
      by simpa using hω.small.add hv.small⟩, ?_⟩
  intro x hu hconf htan
  have hbound := (hB _ (hs x)).trans (le_max_right 0 B)
  refine ⟨hbound, ?_, hconf, ?_, ?_⟩
  · obtain ⟨u, hu, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hu
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hne)
    rw [← hconf u hu]
    exact ContinuousLinearMap.le_of_opNorm_le _ hbound _
  · intro y hy hxy
    obtain ⟨u, hu, he⟩ := htan y hy hxy
    exact ⟨u, hu, he.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (hv.nonneg _ (dist_pos.mpr hxy))) dist_nonneg)⟩
  · intro y _ hxy z hz
    have hd : segment ℝ (ι x) (ι y) ⊆ closedBall (ι x) (dist x y) := by
      apply (convex_closedBall _ _).segment_subset
      · exact mem_closedBall_self dist_nonneg
      · rw [mem_closedBall, hι.dist_eq, dist_comm]
    exact ⟨hF.differentiable one_ne_zero z,
      (hmod z (hseg x y hz) _ (hs x) _ (mem_closedBall.mp (hd hz))).trans
        (le_add_of_nonneg_left (hω.nonneg _ (dist_pos.mpr hxy)))⟩

/-- Specialization of the ambient estimate to backward-close plaques. -/
theorem conformal_bounds [CompactSpace X] (hι : Isometry ι)
    (hF : ContDiff ℝ 1 F) (hω : Modulus ω) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ v : ℝ → ℝ, Modulus v ∧ ∀ x : X, U x ≠ ⊥ →
      (∀ u ∈ U x, ‖fderiv ℝ F (ι x) u‖ = Real.exp (φ x) * ‖u‖) →
      TangentChords T ε ι U ω x → ConformalAt T ε φ v ι F U B x :=
  pair_conformal_bounds (R := fun x y => y ∈ plaque T ε x) (U := U) (φ := φ) hι hF hω

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ]

/-- **Conformal expansion on tangent directions.** The derivative is conformal
on nonzero subspaces approximating the backward-close plaques. A positive
uniform lower bound on its logarithmic expansion supplies a sufficiently
small scale at which the generating partition is subordinate. The exact
conditional dimension is the KS entropy divided by the mean log expansion. -/
theorem exists_exact_of_conformal (hT : Ergodic T μ) (hε : 0 < ε)
    (hι : Isometry ι) (hF : ContDiff ℝ 1 F) (he : ∀ x, F (ι x) = ι (T x))
    (hω : Modulus ω) (htan : ∀ᵐ x ∂μ, TangentChords T ε ι U ω x)
    (hu : ∀ᵐ x ∂μ, U x ≠ ⊥) (hφ : Integrable φ μ)
    (hc : 0 < c) (hmin : ∀ᵐ x ∂μ, c ≤ φ x)
    (hconf : ∀ᵐ x ∂μ, ∀ u ∈ U x, ‖fderiv ℝ F (ι x) u‖ = Real.exp (φ x) * ‖u‖) :
    ∃ δ ∈ Ioo 0 ε, ∃ (L : Label X) (h : ℝ), (h : EReal) = ksEntropy μ T ∧
      ObservationData μ T L h ∧ Subordinate μ T δ (Real.exp (-(∫ x, φ x ∂μ) / 2)) L.l ∧
      ∀ᵐ x ∂μ, LedrappierYoung.Exact (L.law μ x) (h / ∫ z, φ z ∂μ) := by
  obtain ⟨B, hB, v, hv, hbound⟩ :=
    conformal_bounds (T := T) (φ := φ) (ε := ε) (U := U) hι hF hω
  have hm : Modulus (fun t => (1 + 2 * B) * v t) := by
    have hp : 0 ≤ 1 + 2 * B := by positivity
    exact ⟨fun t ht => mul_nonneg hp (hv.nonneg t ht),
      fun _ ha _ hb h => mul_le_mul_of_nonneg_left (hv.mono ha hb h) hp,
      by simpa using hv.small.const_mul (1 + 2 * B)⟩
  obtain ⟨δ, hδ, hgap⟩ :=
    (Eventually.and (Ioo_mem_nhdsGT hε) (hm.small.eventually_lt_const hc)).exists
  refine ⟨δ, hδ, exists_exact_of_expansion hT hδ.1 hφ hm hgap hmin ?_⟩
  filter_upwards [hu, hconf, htan, hmin] with x hx hx' hx'' hmc
  exact (hbound x hx hx' hx'').logRatio hι he hv hδ.2.le (hgap.trans_le hmc)


private theorem log_scaled {a p m v : ℝ} (hm : 0 < m) (ha : m ≤ a)
    (hb : m ≤ Real.exp p) (he : |a - Real.exp p| ≤ v) :
    |Real.log a - p| ≤ v / m := by
  have h₁ := (one_le_div hm).mpr ha
  have h₂ := (one_le_div hm).mpr hb
  have h : |Real.log (a / m) - Real.log (Real.exp p / m)| ≤
      |a / m - Real.exp p / m| := by
    rcases le_total (Real.exp p / m) (a / m) with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (zero_lt_one.trans_le h₂) h))]
      exact (log_upper h₁ h₂ h).trans (le_abs_self _)
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
        (Real.log_le_log (zero_lt_one.trans_le h₁) h)), abs_sub_comm]
      exact (log_upper h₂ h₁ h).trans (le_abs_self _)
  rw [Real.log_div (hm.trans_le ha).ne' hm.ne', Real.log_div (Real.exp_pos _).ne' hm.ne',
    Real.log_exp, sub_sub_sub_cancel_right, ← sub_div, abs_div, abs_of_pos hm] at h
  exact h.trans (div_le_div_of_nonneg_right he hm.le)

omit [MeasurableSpace X] [BorelSpace X] in
/-- Uniform separation for distant pairs follows from compactness and
injectivity. The derivative estimate controls nearby pairs. -/
private theorem lower_secant (ht : Continuous T) (hω : Modulus ω) (c : ℝ) :
    ∃ m > 0, m ≤ Real.exp c ∧ ∀ x y : X, x ≠ y → c ≤ φ x →
      |dist (T x) (T y) / dist x y - Real.exp (φ x)| ≤ ω (dist x y) →
      m ≤ dist (T x) (T y) / dist x y := by
  have hi : Continuous T.symm := by
    apply (ht.isClosedEmbedding T.injective).isEmbedding.continuous_iff.mpr
    simp only [Function.comp_def, T.apply_symm_apply]
    exact continuous_id
  obtain ⟨D, hD⟩ := Metric.isBounded_iff.mp (isCompact_univ (X := X)).isBounded
  have hp := half_pos (Real.exp_pos c)
  obtain ⟨δ, hδ', hsmall⟩ := (Eventually.and (Ioo_mem_nhdsGT zero_lt_one)
    (hω.small.eventually_lt_const hp)).exists
  have hδ := hδ'.1
  obtain ⟨η, hη, hs⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hi) δ hδ
  have hmax : 0 < max 1 D := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨min (Real.exp c / 2) (η / max 1 D), lt_min hp (div_pos hη hmax),
    (min_le_left _ _).trans (half_le_self (Real.exp_pos c).le), ?_⟩
  intro x y hxy hc he
  have hd := dist_pos.mpr hxy
  by_cases h : dist x y ≤ δ
  · apply (min_le_left _ _).trans
    have hx := he.trans_lt ((hω.mono hd hδ h).trans_lt hsmall)
    linarith [(abs_lt.mp hx).1, Real.exp_le_exp.mpr hc]
  · have hsep : η ≤ dist (T x) (T y) := by
      by_contra! hh
      have h' := hs hh
      rw [T.symm_apply_apply, T.symm_apply_apply] at h'
      exact h h'.le
    apply (min_le_right _ _).trans
    exact (div_le_div_iff₀ hmax hd).mpr (mul_le_mul hsep
      ((hD (mem_univ _) (mem_univ _)).trans (le_max_right _ _)) hd.le dist_nonneg)

omit [BorelSpace X] [IsProbabilityMeasure μ] in
/-- A uniform lower bound on the log expansion suffices to control all
secant ratios on a prescribed relation. The lower bound can be negative. -/
theorem pairRatio_of_conformal (hι : Isometry ι) (hF : ContDiff ℝ 1 F)
    (he : ∀ x, F (ι x) = ι (T x))
    (hω : Modulus ω) (htan : ∀ᵐ x ∂μ, PairTangentChords R ι U ω x)
    (hu : ∀ᵐ x ∂μ, U x ≠ ⊥) (hmin : ∀ᵐ x ∂μ, c ≤ φ x)
    (hconf : ∀ᵐ x ∂μ, ∀ u ∈ U x, ‖fderiv ℝ F (ι x) u‖ = Real.exp (φ x) * ‖u‖) :
    ∃ v : ℝ → ℝ, Modulus v ∧ ∀ᵐ x ∂μ, PairRatio T R φ v x := by
  have ht : Continuous T := by
    apply hι.isEmbedding.continuous_iff.mpr
    have hcomp : ι ∘ T = F ∘ ι := funext fun x => (he x).symm
    rw [hcomp]
    exact hF.continuous.comp hι.continuous
  obtain ⟨B, hB, v, hv, hbound⟩ :=
    pair_conformal_bounds (R := R) (φ := φ) (U := U) hι hF hω
  have hw : Modulus (fun t => (1 + 2 * B) * v t) := by
    have hp : 0 ≤ 1 + 2 * B := by positivity
    exact ⟨fun t ht => mul_nonneg hp (hv.nonneg t ht),
      fun _ ha _ hb h => mul_le_mul_of_nonneg_left (hv.mono ha hb h) hp,
      by simpa using hv.small.const_mul (1 + 2 * B)⟩
  obtain ⟨m, hm, hmc, hsec⟩ := lower_secant (φ := φ) ht hw c
  refine ⟨fun t => (1 + 2 * B) * v t / m,
    ⟨fun t ht => div_nonneg (hw.nonneg t ht) hm.le,
      fun _ ha _ hb h => div_le_div_of_nonneg_right (hw.mono ha hb h) hm.le,
      by simpa using hw.small.div_const m⟩, ?_⟩
  filter_upwards [hu, hconf, htan, hmin] with x hx hx' hx'' hcx
  intro y hy hxy
  have he' := (hbound x hx hx' hx'').ratio hι he hy hxy
  exact log_scaled hm (hsec x y hxy hcx he') (hmc.trans (Real.exp_le_exp.mpr hcx)) he'

end InvariantGraphs.Nonuniform

open InvariantGraphs InvariantGraphs.Nonuniform

namespace LedrappierYoung.Fast.Tower

variable {X I : Type} [MetricSpace X] [MeasurableSpace X] [CompactSpace X] [BorelSpace X]
    [MeasurableSpace I] [StandardBorelSpace I] [Fintype I]
    {T : X ≃ X} {ε D : ℝ} {ρ : ℕ → ℝ} {q : ℕ} {μ : Measure X} [IsProbabilityMeasure μ]
    {a : X → I} {L : ℕ → Label X} {φ : X → ℝ} {ω : ℝ → ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : X → E} {F : E → E} {U : X → Submodule ℝ E} {c : ℝ}

/-- The first exact conditional dimension from the ambient C¹ derivative.
Only chords of the fastest tube have to approach the conformal directions.
The expansion may vary and even be negative in logarithmic units at some
centers. The resulting entropy is the partial entropy of the first label. -/
theorem first_exact_of_conformal (H : Tower μ T ε D ρ q a L) (ht : Ergodic T μ)
    (hι : Isometry ι) (hF : ContDiff ℝ 1 F) (he : ∀ x, F (ι x) = ι (T x))
    (hω : Modulus ω) (htan : ∀ᵐ x ∂μ, PairTangentChords (Tube T (ρ 1) D) ι U ω x)
    (hu : ∀ᵐ x ∂μ, U x ≠ ⊥) (hφ : Integrable φ μ) (hχ : 0 < ∫ x, φ x ∂μ)
    (hmin : ∀ᵐ x ∂μ, c ≤ φ x)
    (hconf : ∀ᵐ x ∂μ, ∀ u ∈ U x, ‖fderiv ℝ F (ι x) u‖ = Real.exp (φ x) * ‖u‖) :
    let h := condEntropy μ (L 1).alg
      (PartitionBridge.symbol μ (H.measurable.comp ht.measurable)).cells
    ∀ᵐ x ∂μ, InvariantGraphs.LedrappierYoung.Exact ((L 1).law μ x) (h / ∫ z, φ z ∂μ) := by
  obtain ⟨_, hv, hratio⟩ := pairRatio_of_conformal hι hF he hω htan hu hmin hconf
  exact H.first_exact ht hφ hχ hv hratio

end LedrappierYoung.Fast.Tower
