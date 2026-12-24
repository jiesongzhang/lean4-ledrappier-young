import BothTimes
import LedrappierYoung.Slack
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Marking visits to backward tubes of a compact block

The weighted backward distance to a compact set need not be continuous
in the ambient metric. Its truncated sublevels are closed by compact
projection. A typical cut of this distance records membership stably
at every past time under sufficiently small faster perturbations.
-/

open Filter MeasureTheory Set SmoothDynamics.BoundaryClearance
open scoped ENNReal

namespace LedrappierYoung.Recurrent

variable {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {F : X → X} {K : Set X} {r t b : ℝ}

/-- The truncated backward distance, specified by its closed sublevels. -/
private theorem tube_height (hc : Continuous F) (hK : IsCompact K) (hr : 0 < r) (t : ℝ) :
    ∃ f : X → ℝ, Measurable f ∧ ∀ x a, f x ≤ a ↔ r ≤ a ∨
      ∃ z ∈ K, ∀ n : ℕ, dist (F^[n] z) (F^[n] x) ≤ a * scale (-t) n := by
  let S (x : X) := {a : ℝ | r ≤ a ∨
    ∃ z ∈ K, ∀ n : ℕ, dist (F^[n] z) (F^[n] x) ≤ a * scale (-t) n}
  have closed : IsClosed {p : X × ℝ | p.2 ∈ S p.1} := by
    let A := {q : (X × ℝ) × X | q.2 ∈ K ∧
      ∀ n : ℕ, dist (F^[n] q.2) (F^[n] q.1.1) ≤ q.1.2 * scale (-t) n}
    have hA : IsClosed A := by
      unfold A
      rw [ofPred_and, ofPred_forall]
      refine IsClosed.inter (hK.isClosed.preimage continuous_snd) ?_
      exact isClosed_iInter fun n => isClosed_le
        (((hc.iterate n).comp continuous_snd).dist
          ((hc.iterate n).comp (continuous_fst.comp continuous_fst)))
        ((continuous_snd.comp continuous_fst).mul continuous_const)
    have heq : {p : X × ℝ | p.2 ∈ S p.1} =
        {p : X × ℝ | r ≤ p.2} ∪ Prod.fst '' A := by
      ext p
      apply or_congr_right
      constructor
      · rintro ⟨z, hz⟩
        exact ⟨(p, z), hz, rfl⟩
      · rintro ⟨⟨q, z⟩, hz, rfl⟩
        exact ⟨z, hz⟩
    rw [heq]
    exact (isClosed_le continuous_const continuous_snd).union
      (isClosedMap_fst_of_compactSpace _ hA)
  let f x := sInf (S x)
  have least (x : X) : IsLeast (S x) (f x) := by
    have h : IsClosed (S x) :=
      closed.preimage ((continuous_const (y := x)).prodMk continuous_id)
    refine h.isLeast_csInf ⟨r, Or.inl le_rfl⟩ ⟨0, ?_⟩
    rintro a (ha | ⟨z, _, hz⟩)
    · exact hr.le.trans ha
    · simpa [scale] using dist_nonneg.trans (hz 0)
  have spec (x : X) (a : ℝ) : f x ≤ a ↔ a ∈ S x := by
    refine ⟨fun ha => ?_, fun h => (least x).2 h⟩
    rcases (least x).1 with h | ⟨z, hz, h⟩
    · exact Or.inl (h.trans ha)
    · exact Or.inr ⟨z, hz, fun n =>
        (h n).trans (mul_le_mul_of_nonneg_right ha (scale_pos _ _).le)⟩
  refine ⟨f, measurable_of_Iic fun a => ?_, spec⟩
  have heq : f ⁻¹' Iic a = {x | a ∈ S x} := Set.ext fun x => spec x a
  rw [heq]
  exact (closed.preimage (continuous_id.prodMk (continuous_const (y := a)))).measurableSet

variable {T : X ≃ X} {μ : Measure X} [IsProbabilityMeasure μ]

/-- A positive-measure marker inside a backward tube around the block
`K`. A sufficiently small perturbation at rate `b` preserves every marker
in the past, including the marker at time zero. -/
theorem marker_tube (hi : MeasurePreserving T.symm μ μ) (hc : Continuous T.symm)
    (hK : IsCompact K) (hμ : 0 < μ K) (hr : 0 < r) (ht : 0 < t) (hb : t < b) :
    ∃ G : Set X, MeasurableSet G ∧ 0 < μ G ∧
      (∀ x ∈ G, ∃ z ∈ K, ∀ n : ℕ,
        dist (T.symm^[n] z) (T.symm^[n] x) ≤ r * scale (-t) n) ∧
      ∀ᵐ x ∂μ, ∃ δ : ℝ, 0 < δ ∧ ∀ y,
        (∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] y) ≤ δ * scale (-b) n) →
        ∀ n : ℕ, T.symm^[n] x ∈ G ↔ T.symm^[n] y ∈ G := by
  obtain ⟨f, hf, spec⟩ := tube_height hc hK hr t
  have move (x y : X) (a : ℝ) (ha : 0 < a)
      (h : ∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] y) ≤ a * scale (-t) n) :
      f y ≤ f x + a := by
    apply (spec y _).mpr
    rcases (spec x _).mp le_rfl with hcap | ⟨z, hz, hzx⟩
    · exact Or.inl (hcap.trans (le_add_of_nonneg_right ha.le))
    · refine Or.inr ⟨z, hz, fun n => ?_⟩
      rw [add_mul]
      exact (dist_triangle _ _ _).trans (add_le_add (hzx n) (h n))
  have hs : Summable (scale (-b)) := by
    unfold scale
    simpa only [Real.exp_nat_mul] using summable_geometric_of_lt_one
      (Real.exp_pos (-b)).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (ht.trans hb)))
  have hvol : volume (Ioo 0 r) ≠ 0 := by
    rw [Real.volume_Ioo, sub_zero]
    exact (ENNReal.ofReal_pos.mpr hr).ne'
  obtain ⟨c, hc', hc''⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hvol
    (ae_restrict_of_ae (ae_summable_layers μ hf hs))
  have hsub : K ⊆ {x | f x ≤ c} := by
    intro x hx
    refine (spec x c).mpr (Or.inr ⟨x, hx, fun n => ?_⟩)
    rw [dist_self]
    exact (mul_pos hc'.1 (scale_pos _ _)).le
  refine ⟨{x | f x ≤ c}, measurableSet_le hf measurable_const,
    hμ.trans_le (measure_mono hsub), ?_, ?_⟩
  · intro x hx
    obtain ⟨z, hz, h⟩ := ((spec x c).mp hx).resolve_left hc'.2.not_ge
    exact ⟨z, hz, fun n => (h n).trans (mul_le_mul_of_nonneg_right hc'.2.le (scale_pos _ _).le)⟩
  filter_upwards [ae_clearance_of_summable (b := fun x => |f x - c|) hi
    (scale_pos (-b)) hc''] with x hx
  obtain ⟨δ, hδ, hgap⟩ := hx
  refine ⟨δ / 2, half_pos hδ, fun y hy n => ?_⟩
  let a := δ / 2 * scale (-b) n
  have ha : 0 < a := mul_pos (half_pos hδ) (scale_pos _ _)
  have he : a < |f (T.symm^[n] x) - c| :=
    (mul_lt_mul_of_pos_right (half_lt_self hδ) (scale_pos _ _)).trans_le (hgap n)
  have hnear (j : ℕ) :
      dist (T.symm^[j] (T.symm^[n] x)) (T.symm^[j] (T.symm^[n] y)) ≤ a * scale (-t) j := by
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
    have hscale : scale (-b) (j + n) = scale (-b) n * scale (-b) j := by
      rw [scale, scale, scale, Nat.cast_add, add_mul, add_comm, Real.exp_add]
    refine (hy _).trans ?_
    rw [hscale, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (neg_le_neg hb.le) (Nat.cast_nonneg _))) ha.le
  have hxy := move _ _ _ ha hnear
  have hyx := move (T.symm^[n] y) (T.symm^[n] x) _ ha fun j => by
    rw [dist_comm]
    exact hnear j
  change f (T.symm^[n] x) ≤ c ↔ f (T.symm^[n] y) ≤ c
  rcases le_or_gt (f (T.symm^[n] x)) c with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at he
    exact iff_of_true h (by linarith only [hxy, he])
  · rw [abs_of_pos (sub_pos.mpr h)] at he
    exact iff_of_false h.not_ge (by linarith only [hyx, he])

end LedrappierYoung.Recurrent
