import LedrappierYoung.PastEndpoint
import ConditionalDimension

/-!
# Local equality of atoms and conditional dimensions

If the traces of two atoms on a conull set agree near almost every
centre, then the two conditional laws there are proportional. The
constant and the neighbourhood need not be chosen measurably. A
countable basis lets us work inside each conditional measure without
assuming joint measurability of local dimension.
-/

open MeasureTheory Filter Set Metric TopologicalSpace InvariantGraphs
open InvariantGraphs.LedrappierYoung
open SmoothDynamics.LocalDimension SmoothDynamics.ConditionalTower
open SmoothDynamics.ConditionalPlaques SmoothDynamicsErgodic
open scoped Topology

namespace LedrappierYoung

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [CompactSpace X]
    [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {L M : Label X} {d : ℝ}

private theorem factor_on_ball {W : Set X} (hW : ∀ᵐ x ∂μ, x ∈ W)
    (href : ∀ x y, M.l x = M.l y → L.l x = L.l y)
    (hg : ∀ᵐ x ∂μ, ∃ r : ℝ, 0 < r ∧ ∀ y ∈ W, dist x y < r →
      L.l x = L.l y → M.l x = M.l y) :
    ∀ᵐ x ∂μ, ∃ r c : ℝ, 0 < r ∧ 0 < c ∧ ∀ s : Set X, MeasurableSet s →
      s ⊆ ball x r → (L.law μ x).real s = c * (M.law μ x).real s := by
  have hchain := ae_real_inter_fiber (μ := μ) M.meas (Fast.algebra_le L.meas M.meas href)
  filter_upwards [hg, hchain, ae_ae_condExpKernel L.meas.comap_le hW,
    ae_same_label (μ := μ) L.meas, ae_mem_support (μ := μ) L.meas.comap_le]
    with x hx hres hfull hsame hsupp
  obtain ⟨r, hr, h⟩ := hx
  let : IsProbabilityMeasure (L.law μ x) := by unfold Label.law; infer_instance
  let F := {y | M.l y = M.l x}
  have hsub : ball x r ≤ᵐ[L.law μ x] F := by
    filter_upwards [hfull, hsame] with y hy he
    exact fun hb => (h y hy (by rwa [dist_comm, ← mem_ball]) he.symm).symm
  have hp : 0 < L.law μ x (ball x r) :=
    (Measure.mem_support_iff_forall x).mp hsupp _ (ball_mem_nhds x hr)
  refine ⟨r, (L.law μ x).real F, hr,
    ENNReal.toReal_pos (hp.trans_le (measure_mono_ae hsub)).ne' (measure_ne_top _ _), ?_⟩
  intro s hs hi
  refine Eq.trans (measureReal_congr (t := s ∩ F) ?_) (hres s hs)
  filter_upwards [hsub] with y hy
  exact ⟨fun hys => ⟨hys, hy (hi hys)⟩, fun hys => hys.1⟩

/-- Two label partitions with the same local traces on a conull set
have proportional conditional laws on a neighbourhood of almost every
centre. Neither partition needs to refine the other globally. -/
theorem local_law_proportional {W : Set X} (hW : ∀ᵐ x ∂μ, x ∈ W)
    (hg : ∀ᵐ x ∂μ, ∃ r : ℝ, 0 < r ∧ ∀ y ∈ W, dist x y < r →
      (L.l x = L.l y ↔ M.l x = M.l y)) :
    ∀ᵐ x ∂μ, ∃ r c : ℝ, 0 < r ∧ 0 < c ∧ ∀ s : Set X, MeasurableSet s →
      s ⊆ ball x r → (M.law μ x).real s = c * (L.law μ x).real s := by
  let J : Label X := ⟨L.Y × M.Y, inferInstance, inferInstance,
    fun x => (L.l x, M.l x), L.meas.prodMk M.meas⟩
  have hL := factor_on_ball (L := L) (M := J) hW (fun _ _ h => congrArg Prod.fst h) (by
    filter_upwards [hg] with x hx
    obtain ⟨r, hr, he⟩ := hx
    exact ⟨r, hr, fun y hy hd hl => Prod.ext hl ((he y hy hd).mp hl)⟩)
  have hM := factor_on_ball (L := M) (M := J) hW (fun _ _ h => congrArg Prod.snd h) (by
    filter_upwards [hg] with x hx
    obtain ⟨r, hr, he⟩ := hx
    exact ⟨r, hr, fun y hy hd hm => Prod.ext ((he y hy hd).mpr hm) hm⟩)
  filter_upwards [hL, hM] with x hx hy
  obtain ⟨r, a, hr, ha, hf⟩ := hx
  obtain ⟨s, b, hs, hb, hg'⟩ := hy
  refine ⟨min r s, b / a, lt_min hr hs, div_pos hb ha, fun U hU hsub => ?_⟩
  rw [hg' U hU (hsub.trans (ball_subset_ball (min_le_right _ _))),
    hf U hU (hsub.trans (ball_subset_ball (min_le_left _ _))), ← mul_assoc,
    div_mul_cancel₀ _ ha.ne']

omit [BorelSpace X] in
/-- For an arbitrary predicate a countable basis suffices to pass from
local almost-everywhere validity to global almost-everywhere validity. -/
private theorem ae_from_local {ν : Measure X} {p : X → Prop}
    (h : ∀ᵐ x ∂ν, ∃ U ∈ 𝓝 x, ∀ᵐ y ∂ν, y ∈ U → p y) :
    ∀ᵐ x ∂ν, p x := by
  have hall : ∀ᵐ x ∂ν, ∀ U ∈ countableBasis X,
      (∀ᵐ y ∂ν, y ∈ U → p y) → x ∈ U → p x := by
    refine (ae_ball_iff (countable_countableBasis X)).mpr ?_
    intro U _
    by_cases hU : ∀ᵐ y ∂ν, y ∈ U → p y
    · exact hU.mono fun _ hy _ => hy
    · exact ae_of_all _ fun _ he => (hU he).elim
  filter_upwards [hall, h] with x hx hy
  obtain ⟨U, hU, hgood⟩ := hy
  obtain ⟨V, hV, hxV, hVU⟩ := (isBasis_countableBasis X).mem_nhds_iff.mp hU
  exact hx V hV (hgood.mono fun _ hz h => hz (hVU h)) hxV

omit [CompactSpace X] in
private theorem dimension_on_ball {ν ξ : Measure X} [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ξ] {x : X} {r c : ℝ} (hc : 0 < c)
    (he : ∀ s : Set X, MeasurableSet s → s ⊆ ball x r → ν.real s = c * ξ.real s)
    (hd : ∀ᵐ z ∂ξ, HasLocalDimension ξ z d) :
    ∀ᵐ z ∂ν, z ∈ ball x r → HasLocalDimension ν z d := by
  obtain ⟨N, hN, hm, hn⟩ := exists_measurable_superset_of_null (ae_iff.mp hd)
  have hnull : ν (N ∩ ball x r) = 0 := by
    rw [← measureReal_eq_zero_iff, he _ (hm.inter measurableSet_ball) inter_subset_right,
      (measureReal_eq_zero_iff).mpr (measure_mono_null inter_subset_left hn), mul_zero]
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with z hz hz'
  have hdim : HasLocalDimension ξ z d := of_not_not fun h => hz ⟨hN h, hz'⟩
  obtain ⟨R, hR, hsub⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds hz')
  refine hdim.of_comparison hc hc zero_lt_one zero_lt_one ?_
  filter_upwards [Ioo_mem_nhdsGT hR] with t ht
  rw [one_mul, he _ measurableSet_ball ((ball_subset_ball ht.2.le).trans hsub)]
  exact ⟨le_rfl, le_rfl⟩

/-- Exact dimensionality of the conditional laws depends only on the
local traces of the atoms on a common conull set. -/
theorem local_dimension_transfer {W : Set X} (hW : ∀ᵐ x ∂μ, x ∈ W)
    (hg : ∀ᵐ x ∂μ, ∃ r : ℝ, 0 < r ∧ ∀ y ∈ W, dist x y < r →
      (L.l x = L.l y ↔ M.l x = M.l y))
    (hd : ∀ᵐ x ∂μ, Exact (L.law μ x) d) :
    ∀ᵐ x ∂μ, Exact (M.law μ x) d := by
  have h := ae_ae_condExpKernel M.meas.comap_le ((local_law_proportional hW hg).and hd)
  filter_upwards [h, ae_same_label (μ := μ) M.meas] with x hx hsame
  let : IsProbabilityMeasure (M.law μ x) := by unfold Label.law; infer_instance
  have hlocal : ∀ᵐ z ∂M.law μ x, HasLocalDimension (M.law μ x) z d := by
    apply ae_from_local
    filter_upwards [hx, hsame] with y hy hxy
    obtain ⟨⟨r, c, hr, hc, he⟩, hdim⟩ := hy
    have hlaw : M.law μ y = M.law μ x := law_eq_of_label_eq hxy
    let : IsProbabilityMeasure (L.law μ y) := by unfold Label.law; infer_instance
    rw [hlaw] at he
    exact ⟨ball y r, ball_mem_nhds y hr, dimension_on_ball hc he hdim.1⟩
  exact ⟨hlocal, dimensions_of_exact hlocal⟩

end LedrappierYoung
