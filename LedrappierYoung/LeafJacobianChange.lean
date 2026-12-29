import LedrappierYoung.GlobalAtom
import LedrappierYoung.GapLeaf
import Mathlib.MeasureTheory.Function.FactorsThrough

/-!
# Restricting a leaf Jacobian to increasing atoms

For the change of variables the next atom lies in the current atom.
Thus the restriction of each whole leaf measure to its atom transforms
by the same Jacobian. For absolute continuity it suffices that almost
every conditional sample lies on the strong leaf through the centre.
-/

open MeasureTheory ProbabilityTheory Set InvariantGraphs Filter
open SmoothDynamics.FastLeaves SmoothDynamics.ConditionalPlaques
open SmoothDynamics.ConditionalTower
open scoped ENNReal

namespace LedrappierYoung

section Restriction

variable {X : Type} [mX : MeasurableSpace X] {μ H : Measure X} {T : X ≃ᵐ X}
    {L : Label X} {D : X → Set X} {V : @Kernel X X L.alg mX} {J : X → ℝ}

/-- Restriction to the label atom gives the fibre property, even when
the leaf set is not known to be measurable. -/
theorem leaf_kernel_fibre
    (hV : ∀ᵐ x ∂μ, V x = H.restrict (D x ∩ {y | L.l y = L.l x})) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂V x, L.l y = L.l x := by
  filter_upwards [hV] with x hx
  have ha : MeasurableSet {y | L.l y = L.l x} := measurableSet_eq_fun L.meas measurable_const
  rw [hx, inter_comm, ← Measure.restrict_restrict ha]
  exact ae_restrict_mem ha

/-- The next atom determines the present atom. This restricts a
whole-leaf change of variables to the piece in the next atom. -/
theorem leaf_jacobian_change (ht : MeasurePreserving T μ μ)
    (hinc : L.alg ≤ MeasurableSpace.comap T L.alg)
    (hV : ∀ᵐ x ∂μ, V x = H.restrict (D x ∩ {y | L.l y = L.l x}))
    (hchange : ∀ᵐ x ∂μ, ∀ s : Set X, MeasurableSet s →
      H.restrict (D (T x)) s = ∫⁻ y in T ⁻¹' s, ENNReal.ofReal (Real.exp (J y)) ∂H.restrict (D x)) :
    ∀ᵐ x ∂μ, ∀ s : Set X, MeasurableSet s →
      V (T x) s = ∫⁻ y in T ⁻¹' s ∩ {y | L.l (T y) = L.l (T x)},
        ENNReal.ofReal (Real.exp (J y)) ∂V x := by
  let A (x : X) := {y | L.l y = L.l x}
  have hm (x : X) : MeasurableSet (A x) := measurableSet_eq_fun L.meas measurable_const
  have hv : ∀ᵐ x ∂μ, V x = (H.restrict (D x)).restrict (A x) := by
    filter_upwards [hV] with x hx
    rw [Measure.restrict_restrict (hm x), inter_comm]
    exact hx
  have hl : Measurable[L.space.comap (L.l ∘ T)] L.l := by
    apply measurable_iff_comap_le.mpr
    rw [← MeasurableSpace.comap_comp]
    exact hinc
  filter_upwards [hv, ht.quasiMeasurePreserving.ae hv, hchange] with x hx htx hc s hs
  have hsub : T ⁻¹' s ∩ T ⁻¹' A (T x) ⊆ A x := fun _ hy => hl.factorsThrough hy.2
  change V (T x) s = ∫⁻ y in T ⁻¹' s ∩ T ⁻¹' A (T x), ENNReal.ofReal (Real.exp (J y)) ∂V x
  rw [htx, Measure.restrict_apply hs, hc _ (hs.inter (hm (T x))), preimage_inter, hx]
  symm
  rw [
    Measure.restrict_restrict ((T.measurable hs).inter (T.measurable (hm (T x)))),
    inter_eq_left.mpr hsub]

/-- Once a conditional law is carried by the leaf and the label atom,
absolute continuity can be tested against the ambient measure itself. -/
theorem leaf_kernel_ac_iff [StandardBorelSpace X] [IsProbabilityMeasure μ]
    (hV : ∀ᵐ x ∂μ, V x = H.restrict (D x ∩ {y | L.l y = L.l x}))
    (hleaf : ∀ᵐ x ∂μ, ∀ᵐ y ∂L.law μ x, y ∈ D x) :
    ∀ᵐ x ∂μ, L.law μ x ≪ V x ↔ L.law μ x ≪ H := by
  filter_upwards [hV, hleaf, ae_same_label (μ := μ) L.meas] with x hx hd ha
  have hs : ∀ᵐ y ∂L.law μ x, y ∈ D x ∩ {z | L.l z = L.l x} := hd.and ha
  rw [hx]
  refine ⟨fun h => h.trans Measure.restrict_le_self.absolutelyContinuous, fun h => ?_⟩
  have hr := h.restrict (D x ∩ {z | L.l z = L.l x})
  rwa [Measure.restrict_eq_self_of_ae_mem hs] at hr

end Restriction

section StrongLeaf

variable {X : Type} [MetricSpace X] {χ : ℝ}

/-- Simultaneously shifting a pair preserves every strong-leaf test. -/
theorem mem_strongLeaf_apply_iff {T : X ≃ X} {x y : X} :
    T y ∈ strongLeaf T χ (T x) ↔ y ∈ strongLeaf T χ x :=
  ⟨fun h a ha hχ => mem_apply_iff.mp (h a ha hχ),
    fun h a ha hχ => mem_apply_iff.mpr (h a ha hχ)⟩

variable [mX : MeasurableSpace X] [BorelSpace X] {μ H : Measure X}
    {T : X ≃ᵐ X} {L : Label X} {V : @Kernel X X L.alg mX} {J : X → ℝ}

/-- Measurability of a whole strong leaf follows from tail tests
at rational rates. Only measurability of the inverse is needed. -/
theorem measurableSet_strongLeaf (T : X ≃ᵐ X) (χ : ℝ) (x : X) :
    MeasurableSet (strongLeaf T.toEquiv χ x) := by
  let Q := {q : ℚ // 0 < (q : ℝ) ∧ (q : ℝ) < χ}
  let B (q : Q) (n : ℕ) :=
    {y | dist (T.symm^[n] x) (T.symm^[n] y) ≤ Real.exp (-(q.val : ℝ) * n)}
  have he : strongLeaf T.toEquiv χ x = ⋂ q : Q, ⋃ N : ℕ, ⋂ n ≥ N, B q n := by
    ext y
    constructor
    · intro hy
      refine mem_iInter.mpr fun q => ?_
      have h := eventually_dist_lt (hy q.val q.property.1 q.property.2) zero_lt_one
        (R := fun n => Real.exp (-(q.val : ℝ) * n)) (Eventually.of_forall fun _ => by simp)
      obtain ⟨N, hN⟩ := eventually_atTop.mp h
      exact mem_iUnion.mpr ⟨N, mem_iInter₂.mpr fun n hn => (hN n hn).le⟩
    · intro hy a ha haχ
      obtain ⟨q, hq, hqχ⟩ := exists_rat_btwn haχ
      obtain ⟨N, hN⟩ := mem_iUnion.mp (mem_iInter.mp hy ⟨q, ha.trans hq, hqχ⟩)
      refine mem_iff_exp_bound.mpr ⟨q, hq, 1, zero_le_one, eventually_atTop.mpr ⟨N, ?_⟩⟩
      intro n hn
      rw [one_mul]
      exact mem_iInter₂.mp hN n hn
  rw [he]
  refine MeasurableSet.iInter fun q => MeasurableSet.iUnion fun N =>
    MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => ?_
  have hd : Continuous (fun z : X => dist (T.symm^[n] x) z) := continuous_const.dist continuous_id
  exact measurableSet_le (hd.measurable.comp (T.symm.measurable.iterate n)) measurable_const

/-- A Jacobian formula on measurable subsets of every typical strong
leaf implies the atom formula for the induced family. -/
theorem strong_leaf_jacobian_change (ht : MeasurePreserving T μ μ)
    (hinc : L.alg ≤ MeasurableSpace.comap T L.alg)
    (hV : ∀ᵐ x ∂μ, V x = H.restrict (strongLeaf T.toEquiv χ x ∩ {y | L.l y = L.l x}))
    (hchange : ∀ᵐ x ∂μ, ∀ s : Set X, MeasurableSet s → s ⊆ strongLeaf T.toEquiv χ x →
      H (T '' s) = ∫⁻ y in s, ENNReal.ofReal (Real.exp (J y)) ∂H) :
    ∀ᵐ x ∂μ, ∀ s : Set X, MeasurableSet s →
      V (T x) s = ∫⁻ y in T ⁻¹' s ∩ {y | L.l (T y) = L.l (T x)},
        ENNReal.ofReal (Real.exp (J y)) ∂V x := by
  refine leaf_jacobian_change (D := strongLeaf T.toEquiv χ) ht hinc hV ?_
  filter_upwards [hchange] with x hx s hs
  have he : T '' (T ⁻¹' s ∩ strongLeaf T.toEquiv χ x) = s ∩ strongLeaf T.toEquiv χ (T x) := by
    ext y
    obtain ⟨z, rfl⟩ := T.surjective y
    constructor
    · rintro ⟨u, hu, he⟩
      obtain rfl := T.injective he
      exact ⟨hu.1, mem_strongLeaf_apply_iff.mpr hu.2⟩
    · intro hz
      exact ⟨z, ⟨hz.1, mem_strongLeaf_apply_iff.mp hz.2⟩, rfl⟩
  rw [Measure.restrict_apply hs, Measure.restrict_restrict (T.measurable hs), ← he]
  exact hx _ ((T.measurable hs).inter (measurableSet_strongLeaf T χ x)) inter_subset_right

/-- Increasing fast partitions have conditional laws carried by the
strong leaf defined by all strictly smaller positive rates. -/
theorem FastPartition.ae_mem_strongLeaf [CompactSpace X] [IsProbabilityMeasure μ]
    {S : X ≃ X} (hL : FastPartition μ S χ L) (ht : MeasurePreserving S.symm μ μ)
    (hi : Continuous S.symm) (hinc : L.alg ≤ MeasurableSpace.comap S L.alg) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂L.law μ x, y ∈ strongLeaf S χ x := by
  obtain ⟨Y, hY, h⟩ := hL.global_leaf ht hi hinc
  filter_upwards [hY, ae_ae_condExpKernel L.le hY, ae_same_label (μ := μ) L.meas]
    with x hx hy hs
  filter_upwards [hy, hs] with y hy' he
  exact h x hx y hy' he.symm

end StrongLeaf
end LedrappierYoung
