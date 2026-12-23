import LedrappierYoung.Projection
import LedrappierYoung.Conformal
import LedrappierYoung.PlaqueRank
import LedrappierYoung.TwoStep

/-!
# The multiplicity bound from tangent chords

For an exact conditional law it suffices to find one set of positive outer
mass on which a fixed linear projection has a Lipschitz inverse. A countable
basis supplies such a set even if the tangent subspaces and their retractions
have not been chosen measurably. The only linear structure is on the ambient
finite dimensional normed space.
-/

open MeasureTheory TopologicalSpace Filter Set Metric Module InvariantGraphs
open InvariantGraphs.Nonuniform SmoothDynamics.ConditionalPlaques
open scoped NNReal Topology

namespace LedrappierYoung.Fast

/-- Full outer support in the image without measurability of the map. -/
private theorem ae_patch {X Z : Type*} [MeasurableSpace X] [TopologicalSpace Z]
    [SecondCountableTopology Z] (ν : Measure X) (f : X → Z) (s : Set X) :
    ∀ᵐ x ∂ν, x ∈ s → ∀ t ∈ 𝓝 (f x), 0 < ν (s ∩ f ⁻¹' t) := by
  obtain ⟨B, hB, _, hb⟩ := exists_countable_basis Z
  have := hB.to_subtype
  have h : ∀ᵐ x ∂ν, ∀ U : B, ν (s ∩ f ⁻¹' U.val) = 0 → x ∉ s ∩ f ⁻¹' U.val :=
    ae_all_iff.mpr fun _ => ae_all_iff.mpr fun hu => measure_eq_zero_iff_ae_notMem.mp hu
  filter_upwards [h] with x hx
  intro hxs t ht
  obtain ⟨V, hv, hxv, hsub⟩ := hb.mem_nhds_iff.mp ht
  have hp : 0 < ν (s ∩ f ⁻¹' V) := pos_iff_ne_zero.mpr fun hz =>
    hx ⟨V, hv⟩ hz ⟨hxs, hxv⟩
  exact hp.trans_le (measure_mono (inter_subset_inter_right s (preimage_mono hsub)))

variable {X : Type} [MetricSpace X] [MeasurableSpace X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : X → E} {U : X → Submodule ℝ E} {ω : ℝ → ℝ} {m : ℕ}

omit [MeasurableSpace X] in
/-- A single projection bounds the dimension of a patch. -/
private theorem dimH_of_projection {S : Set X} {V : Submodule ℝ E} {P : E →L[ℝ] E}
    (hp : ∀ v, P v ∈ V) (hr : finrank ℝ V ≤ m)
    (hd : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2 * ‖P (ι y - ι x)‖) : dimH S ≤ m := by
  let g (x : S) : V := ⟨P (ι x), hp _⟩
  have ha : AntilipschitzWith 2 g := by
    apply AntilipschitzWith.of_le_mul_dist
    intro x y
    rw [NNReal.coe_ofNat, Subtype.dist_eq, dist_comm (g x), Subtype.dist_eq, dist_eq_norm]
    simpa only [g, map_sub] using hd x x.property y y.property
  have he := (isometry_subtype_coe (s := S)).dimH_image Set.univ
  rw [image_univ, Subtype.range_coe] at he
  exact he.le.trans ((ha.le_dimH_image univ).trans ((dimH_mono (subset_univ _)).trans
    ((Real.dimH_univ_eq_finrank V).le.trans (Nat.cast_le.mpr hr))))

/-- Almost-everywhere tangency on a full-measure set suffices. No local
parametrization, bundle measurability or continuity of tangent planes is needed. -/
theorem tangent_rank [SecondCountableTopology X] {ν : Measure X} [IsProbabilityMeasure ν]
    {d : ℝ} {S : Set X} {R : X → X → Prop}
    (hex : InvariantGraphs.LedrappierYoung.Exact ν d)
    (hι : Isometry ι) (hω : Modulus ω) (hs : ∀ᵐ x ∂ν, x ∈ S)
    (hR : ∀ x ∈ S, ∀ y ∈ S, R x y) (ht : ∀ᵐ x ∂ν, PairTangentChords R ι U ω x)
    (hr : ∀ᵐ x ∂ν, finrank ℝ (U x) ≤ m) :
    d ≤ m := by
  choose P hP hmem using fun x => exists_retraction (U x)
  let f (x : X) := (P x, x)
  let A := {x | x ∈ S ∧ PairTangentChords R ι U ω x}
  obtain ⟨z, hz, hrz, hp⟩ := ((hs.and ht).and (hr.and (ae_patch ν f A))).exists
  have hev : ∀ᶠ t in 𝓝[>] (0:ℝ), (2 + ‖P z‖) * ω t < 1 / 4 :=
    (hω.small.const_mul (2 + ‖P z‖)).eventually_lt_const (by simp)
  obtain ⟨δ, hδ, hsmall⟩ := Metric.mem_nhdsWithin_iff.mp hev
  let B := ball (P z) (1/4) ×ˢ ball z (δ/2)
  have hB : B ∈ 𝓝 (f z) := prod_mem_nhds (ball_mem_nhds _ (by norm_num))
    (ball_mem_nhds _ (half_pos hδ))
  apply hex.le_of_patch (hp hz B hB)
  apply dimH_of_projection (ι := ι) (hmem z) hrz
  rintro x ⟨⟨hxs, htx⟩, hpx, hdx⟩ y ⟨⟨hys, _⟩, _, hdy⟩
  by_cases hxy : x = y
  · subst y; simp
  have hpos := dist_pos.mpr hxy
  have hxy' : dist x y < δ := by
    have hdx' : dist x z < δ/2 := hdx
    have hdy' : dist y z < δ/2 := hdy
    linarith [dist_triangle_right x y z]
  have hclose : dist (P x) (P z) < 1/4 := hpx
  have hnorm : 1 + ‖P x‖ ≤ 2 + ‖P z‖ := by
    rw [dist_eq_norm] at hclose
    linarith [norm_sub_norm_le (P x) (P z)]
  have ht' : (1 + ‖P x‖) * ω (dist x y) ≤ 1 / 4 := by
    apply (mul_le_mul_of_nonneg_right hnorm (hω.nonneg _ hpos)).trans
    apply le_of_lt
    apply hsmall
    exact ⟨mem_ball.mpr (by simpa [Real.dist_eq, abs_of_pos hpos] using hxy'), hpos⟩
  obtain ⟨u, hu, herr⟩ := htx y (hR x hxs y hys) hxy
  have he : ‖ι y - ι x‖ = dist x y := by rw [← dist_eq_norm, hι.dist_eq, dist_comm]
  rw [← he] at herr ht' ⊢
  exact project_chord (hP x) hu herr ht' hclose


variable [CompactSpace X] [BorelSpace X] {T : X ≃ X} {μ : Measure X}
    [IsProbabilityMeasure μ] {D ε : ℝ} {ρ : ℕ → ℝ} {q : ℕ}
    {I : Type} [MeasurableSpace I] {a : X → I} {L : ℕ → Label X}

/-- A cumulative rank bound at any level admitting an exact conditional
law and an ambient tangent model. -/
theorem Tower.rank (H : Tower μ T ε D ρ q a L) {i : ℕ} (hi : 1 ≤ i) (hq : i ≤ q)
    {d : ℝ} (hex : ∀ᵐ x ∂μ, InvariantGraphs.LedrappierYoung.Exact ((L i).law μ x) d)
    (hι : Isometry ι) (hω : Modulus ω)
    (ht : ∀ᵐ x ∂μ, PairTangentChords (Tube T (ρ i) D) ι U ω x)
    (hr : ∀ᵐ x ∂μ, finrank ℝ (U x) ≤ m) : d ≤ m := by
  obtain ⟨x, hx, hs, ht', hr'⟩ := (hex.and ((ae_same_label (μ := μ) (L i).meas).and
    ((SmoothDynamics.ConditionalTower.ae_ae_condExpKernel (L i).le ht).and
      (SmoothDynamics.ConditionalTower.ae_ae_condExpKernel (L i).le hr)))).exists
  have : IsProbabilityMeasure ((L i).law μ x) := by unfold Label.law; infer_instance
  refine tangent_rank (S := {y | (L i).l y = (L i).l x}) hx hι hω hs ?_ ht' hr'
  intro y hy z hz
  exact ((H.codes i hi hq y z).mp (Eq.trans hy (Eq.symm hz))).2


open SmoothDynamics.Subordinate

/-- **First entropy increment and its multiplicity bound.**

A local two-step test constructs the fast plaque. The derivative is
conformal only along the indicated nonzero subspaces. The geometric
tangency condition concerns nearby pairs in the contracting set, with
no prescribed partition or conditional measure. Neutral or slower
directions are allowed outside the fast set. -/
theorem exists_conformal_fast (ht : Ergodic T μ) (hi : Continuous T.symm)
    {r s R : ℝ} (hp : 0 < r) (hl : r < 1) (hg : r < s) (hu : TwoStep T R r s)
    (hd : 0 < D) (hR : 2 * D / r ≤ R)
    {F : E → E} (hι : Isometry ι) (hF : ContDiff ℝ 1 F) (he : ∀ x, F (ι x) = ι (T x))
    (hω : Modulus ω)
    (htan : ∀ᵐ x ∂μ, PairTangentChords (fun x y => y ∈ contracting T r x ∧ dist x y ≤ D)
      ι U ω x)
    (hne : ∀ᵐ x ∂μ, U x ≠ ⊥) (hrank : ∀ᵐ x ∂μ, finrank ℝ (U x) ≤ m)
    {φ : X → ℝ} {c : ℝ} (hφ : Integrable φ μ) (hχ : 0 < ∫ x, φ x ∂μ)
    (hmin : ∀ᵐ x ∂μ, c ≤ φ x)
    (hconf : ∀ᵐ x ∂μ, ∀ u ∈ U x, ‖fderiv ℝ F (ι x) u‖ = Real.exp (φ x) * ‖u‖) :
    ∃ (M : Label X) (h δ : ℝ), ObservationData μ T M h ∧
      LocallySubordinate μ T D r M.l ∧ 0 ≤ δ ∧ δ ≤ m ∧
      h = (∫ x, φ x ∂μ) * δ ∧ h ≤ (∫ x, φ x ∂μ) * m ∧
      ∀ᵐ x ∂μ, InvariantGraphs.LedrappierYoung.Exact (M.law μ x) δ := by
  have hsize : D ≤ R := by
    apply le_trans _ hR
    exact (le_div_iff₀ hp).mpr ((mul_le_of_le_one_right hd.le hl.le).trans (by linarith))
  have ht' : ∀ᵐ x ∂μ, PairTangentChords (Tube T r D) ι U ω x := by
    filter_upwards [htan] with x hx
    intro y hy
    exact hx y ⟨hu.contracts hp.le hg hp.le hg hl.le hd.le hsize hy, by simpa using hy 0⟩
  obtain ⟨k, a, L, H, hs⟩ := exists_tower_of_twoStep
    (r := fun _ => r) (s := fun _ => s) (q := 1) ht.toMeasurePreserving hi
    le_rfl (fun _ _ _ => hp) (fun _ _ _ _ _ => le_rfl) hl (fun _ _ _ => hg)
    (fun _ _ _ => hu) hd hR
  have ho := H.observation ht.measurable 1 le_rfl le_rfl
  have hex := H.first_exact_of_conformal ht hι hF he hω ht' hne hφ hχ hmin hconf
  have hd' := H.rank (i := 1) le_rfl le_rfl hex hι hω ht' hrank
  exact ⟨L 1, _, _, ho, hs 1 le_rfl le_rfl,
    div_nonneg (PartialEntropy.oneStep_nonneg ho.step) hχ.le, hd',
    (mul_div_cancel₀ _ hχ.ne').symm, (div_le_iff₀' hχ).mp hd', hex⟩

end LedrappierYoung.Fast
