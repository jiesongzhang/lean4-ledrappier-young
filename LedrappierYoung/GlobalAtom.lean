import LedrappierYoung.LeafPartition
import SmoothDynamics.ConditionalPlaques
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Dynamics.Ergodic.Conservative

/-!
# Global fast leaves for increasing partitions

Use conditional laws to obtain measurable return sets for the local
contraction estimates. Violations at a fixed scale form open sets of
pairs. A null section therefore misses the entire conditional support.
Backward iterates of two regular points with the same label have the
same conditional law. One late return of the first point suffices to
place the second in a contracting neighbourhood.
-/

open MeasureTheory ProbabilityTheory Metric Filter Set InvariantGraphs
open SmoothDynamics.ConditionalTower SmoothDynamics.FastLeaves SmoothDynamics.ConditionalPlaques
open scoped Topology

namespace LedrappierYoung

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ X} {L : Label X} {χ a : ℝ}

/-- A single pair of constants works for the conditional support at
infinitely many backward iterates of almost every centre. -/
private theorem recurring_support_bound (ht : MeasurePreserving T.symm μ μ)
    (hi : Continuous T.symm) {W : Set X} (hW : ∀ᵐ x ∂μ, x ∈ W)
    (hc : Recurrent.ContractsOnAtom μ T W L a) :
    ∀ᵐ x ∂μ, ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∃ᶠ j : ℕ in atTop,
      ∀ y ∈ (L.law μ (T.symm^[j] x)).support, dist (T.symm^[j] x) y < r →
        ∀ n : ℕ, dist (T.symm^[n] (T.symm^[j] x)) (T.symm^[n] y) ≤ C * scale (-a) n := by
  let r (k : ℕ) := 1 / ((k : ℝ) + 1)
  let bad (k m : ℕ) : Set (X × X) := ⋃ n : ℕ, {p | dist p.1 p.2 < r k} ∩
    {p | (m : ℝ) * scale (-a) n < dist (T.symm^[n] p.1) (T.symm^[n] p.2)}
  have ho (k m : ℕ) : IsOpen (bad k m) := by
    apply isOpen_iUnion
    intro n
    exact (isOpen_lt (continuous_fst.dist continuous_snd) continuous_const).inter
      (isOpen_lt continuous_const
        (((hi.iterate n).comp continuous_fst).dist ((hi.iterate n).comp continuous_snd)))
  let G (k m : ℕ) := {x | L.law μ x (Prod.mk x ⁻¹' bad k m) = 0}
  have hm (k m : ℕ) : MeasurableSet (G k m) := by
    let κ := (condExpKernel μ L.alg).comap id (measurable_id'' L.le)
    have hk : Measurable fun x => L.law μ x (Prod.mk x ⁻¹' bad k m) :=
      Kernel.measurable_kernel_prodMk_left (κ := κ) (ho k m).measurableSet
    exact measurableSet_eq_fun hk measurable_const
  have hrec := ae_all_iff.mpr fun k : ℕ => ae_all_iff.mpr fun m : ℕ =>
    ht.conservative.ae_mem_imp_frequently_image_mem (hm k m).nullMeasurableSet
  filter_upwards [hc, ae_ae_condExpKernel L.le hW, ae_same_label (μ := μ) L.meas, hrec]
    with x hx hfull hsame hret
  obtain ⟨C, ρ, hC, hρ, hbound⟩ := hx
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hρ
  obtain ⟨m, hmC⟩ := exists_nat_gt C
  have hxG : x ∈ G k m := by
    change L.law μ x (Prod.mk x ⁻¹' bad k m) = 0
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hfull, hsame] with y hy he hbad
    obtain ⟨n, hd, hn⟩ := mem_iUnion.mp (show (x, y) ∈ bad k m from hbad)
    have hxy : dist x y < ρ := lt_trans hd hk
    exact (not_lt_of_ge ((hbound y hy hxy he.symm n).trans
      (mul_le_mul_of_nonneg_right hmC.le (scale_pos _ _).le))) hn
  refine ⟨r k, m, by unfold r; positivity, hC.trans hmC, (hret k m hxG).mono ?_⟩
  intro j hj y hy hd n
  by_contra! hbad
  let z := T.symm^[j] x
  have hmem : y ∈ Prod.mk z ⁻¹' bad k m := by
    change (z, y) ∈ bad k m
    exact mem_iUnion.mpr ⟨n, hd, hbad⟩
  have hopen : IsOpen (Prod.mk z ⁻¹' bad k m) :=
    (ho k m).preimage (continuous_const.prodMk continuous_id)
  have hpos : 0 < L.law μ z (Prod.mk z ⁻¹' bad k m) :=
    (Measure.mem_support_iff_forall y).mp hy _ (hopen.mem_nhds hmem)
  exact hpos.ne' hj

/-- The increasing condition propagates equality of labels backwards,
so no exceptional pairs need be chosen in individual atoms. -/
theorem FastPartition.global_leaf (hL : FastPartition μ T χ L)
    (ht : MeasurePreserving T.symm μ μ) (hi : Continuous T.symm)
    (hinc : L.alg ≤ MeasurableSpace.comap T L.alg) :
    ∃ Y : Set X, (∀ᵐ x ∂μ, x ∈ Y) ∧ ∀ x ∈ Y, ∀ y ∈ Y, L.l x = L.l y →
      ∀ a : ℝ, 0 < a → a < χ → y ∈ leaf T a x := by
  obtain ⟨W, b, hW, hb, hbχ, hs, hc⟩ := hL
  have hback (u v : X) (he : L.l u = L.l v) : L.l (T.symm u) = L.l (T.symm v) := by
    have hl : Measurable[L.space.comap (L.l ∘ T)] L.l := by
      apply measurable_iff_comap_le.mpr
      rw [← MeasurableSpace.comap_comp]
      exact hinc
    apply hl.factorsThrough
    simpa only [Function.comp_apply, T.apply_symm_apply] using he
  have hsup : ∀ᵐ y ∂μ, ∀ n : ℕ, T.symm^[n] y ∈ (L.law μ (T.symm^[n] y)).support :=
    ae_all_iff.mpr fun n => (ht.iterate n).quasiMeasurePreserving.ae
      (ae_mem_support (μ := μ) L.le)
  have hrec := ae_all_iff.mpr fun q : {q : ℚ // b < (q : ℝ) ∧ (q : ℝ) < χ} =>
    recurring_support_bound ht hi hW (hc q.val q.property.1 q.property.2)
  unfold Recurrent.SubordinateAt at hs
  obtain ⟨Y, hY, hgood⟩ := conull_points (hs.and (hsup.and hrec))
  refine ⟨Y, hY, ?_⟩
  intro x hx y hy he a _ ha
  obtain ⟨_, _, _, hleaf⟩ := (hgood x hx).1
  have hnear := dist_tendsto_zero (hleaf y he) hb.le
  obtain ⟨q, hq, hqχ⟩ := exists_rat_btwn (max_lt hbχ ha)
  obtain ⟨hbq, haq⟩ := max_lt_iff.mp hq
  obtain ⟨r, C, hr, hC, hret⟩ := (hgood x hx).2.2 ⟨q, hbq, hqχ⟩
  obtain ⟨j, hj, hd⟩ := (hret.and_eventually (hnear.eventually_lt_const hr)).exists
  have hlabel (n : ℕ) : L.l (T.symm^[n] x) = L.l (T.symm^[n] y) := by
    induction n with
    | zero => exact he
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hback _ _ ih
  have hyS := (hgood y hy).2.1 j
  rw [← L.constant μ _ _ (hlabel j)] at hyS
  have hshift (n : ℕ) : T.symm^[n] y ∈ leaf T a (T.symm^[n] x) ↔ y ∈ leaf T a x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', mem_symm_apply_iff]
      exact ih
  refine (hshift j).mp (mem_iff_exp_bound.mpr ⟨q, haq, C, hC.le, Eventually.of_forall fun n => ?_⟩)
  rw [mul_comm (-(q : ℝ))]
  exact hj _ hyS hd n

end LedrappierYoung
