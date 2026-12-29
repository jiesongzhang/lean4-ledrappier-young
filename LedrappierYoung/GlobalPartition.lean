import LedrappierYoung.IntegratedVolume
import LedrappierYoung.AsymptoticComponent
import LedrappierYoung.ComponentLaw
import LedrappierYoung.HausdorffAC

/-!
# Conditional measures on one partition of the original probability

A single measurable partition may use different contraction rates on
different components. Its conditional laws are those of the original
probability, evaluated before taking the ergodic decomposition.
-/

open MeasureTheory ProbabilityTheory ErgodicTheory ErgodicTheory.Entropy Bundle Manifold Set Filter
open InvariantGraphs SmoothDynamics.Frame
open scoped Topology ENNReal

namespace LedrappierYoung

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," X ")" => (fun x : X => TangentSpace I(d) x)

/-- On an ergodic component the dimension is that of the strong leaf
at the least positive exponent. The empty positive spectrum gives zero. -/
def IsUnstableDimension (d : ℕ) {X : Type} [MetricSpace X] [MeasurableSpace X]
    [ChartedSpace V(d) X] [RiemannianBundle TX(d,X)]
    (ν : Measure X) (T : X ≃ᵐ X) (m : ℕ) : Prop :=
  (0 < m → ∃ χ, LeastPositive d ν T χ) ∧
    ∀ χ, LeastPositive d ν T χ → ∀ᵐ y ∂ν, dimH (strongLeaf T.toEquiv χ y) = m

/-- A measurable function recording the dimension on each component. -/
def UnstableDimension (d : ℕ) {X : Type} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [CompactSpace X] [ChartedSpace V(d) X] [RiemannianBundle TX(d,X)]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X) (m : X → ℕ) : Prop :=
  Measurable m ∧ (∀ x, m (T x) = m x) ∧ ∀ᵐ x ∂μ,
    let ν := ergodicComponentKernel μ T x
    IsUnstableDimension d ν T (m x) ∧ ∀ᵐ y ∂ν, m y = m x

/-- Backward asymptotic atoms with leafwise interior and containment
on almost every component with a positive exponent. -/
def UnstablePartition (d : ℕ) {X : Type} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [CompactSpace X] [ChartedSpace V(d) X] [RiemannianBundle TX(d,X)]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X) (Q : Label X) : Prop :=
  (∀ᵐ x ∂μ, ∀ᵐ y ∂Q.law μ x,
    Tendsto (fun n : ℕ => dist (T.symm^[n] x) (T.symm^[n] y)) atTop (𝓝 0)) ∧
  ∀ᵐ x ∂μ, ∀ χ, LeastPositive d (ergodicComponentKernel μ T x) T χ →
    LeafPartition (ergodicComponentKernel μ T x) T.toEquiv χ Q

variable {d : ℕ} {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [ChartedSpace V(d) X] [RiemannianBundle TX(d,X)]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X} {Q : Label X}

omit [CompactSpace X] [ChartedSpace V(d) X] [RiemannianBundle TX(d,X)] in
theorem ac_hausdorff_zero (ν : Measure X) : ν ≪ (μH[0] : Measure X) := by
  intro s hs
  rcases s.eq_empty_or_nonempty with h | h
  · rw [h, measure_empty]
  · exact (not_le_of_gt zero_lt_one
      ((Measure.one_le_hausdorffMeasure_zero_of_nonempty h).trans hs.le)).elim

/-- A component determines its unstable dimension independently of
the growth observable, frame and choice of subordinate label. -/
theorem UnstableDimension.unique {m n : X → ℕ} (hm : UnstableDimension d μ T m)
    (hn : UnstableDimension d μ T n) : m =ᵐ[μ] n := by
  filter_upwards [hm.2.2, hn.2.2] with x hx hy
  by_cases h : ∃ χ, LeastPositive d (ergodicComponentKernel μ T x) T χ
  · obtain ⟨χ, hχ⟩ := h
    obtain ⟨_, ha, hb⟩ := ((hx.1.2 χ hχ).and (hy.1.2 χ hχ)).exists
    exact Nat.cast_injective (R := ℝ≥0∞) (ha.symm.trans hb)
  · exact (Nat.eq_zero_of_not_pos (mt hx.1.1 h)).trans (Nat.eq_zero_of_not_pos (mt hy.1.1 h)).symm

theorem IsUnstableDimension.test {m : ℕ} (hm : IsUnstableDimension d μ T m)
    (hQ : ∀ χ, LeastPositive d μ T χ → LeafPartition μ T.toEquiv χ Q) :
    UnstableAC d μ T ↔ ∀ᵐ y ∂μ, Q.law μ y ≪ (μH[(m : ℝ)] : Measure X) := by
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos m with h0 | hp
    · subst m
      simp only [Nat.cast_zero]
      exact Eventually.of_forall fun _ => ac_hausdorff_zero _
    obtain ⟨χ, hχ⟩ := hm.1 hp
    filter_upwards [h χ hχ Q (hQ χ hχ), hm.2 χ hχ] with y hy hd
    obtain ⟨r, hr, ha⟩ := hy
    have he : r = m := Nat.cast_injective (R := ℝ≥0∞) (hr.symm.trans hd)
    rwa [← he]
  · intro h χ hχ P hP
    filter_upwards [((hQ χ hχ).ac_iff hP _).mp h, hm.2 χ hχ] with y hy hd using ⟨m, hd, hy⟩

theorem UnstableDimension.measurable_test {m : X → ℕ} (hm : UnstableDimension d μ T m)
    (Q : Label X) :
    MeasurableSet {y | Q.law μ y ≪ (μH[(m y : ℝ)] : Measure X)} := by
  have hq : Measurable (Q.law μ) := (condExpKernel μ Q.alg).measurable.mono Q.le le_rfl
  have ht (k : ℕ) : MeasurableSet {y | Q.law μ y ≪ (μH[(k : ℝ)] : Measure X)} := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst k
      simp [ac_hausdorff_zero]
    · let : ∀ y, IsFiniteMeasure (Q.law μ y) := fun y => by unfold Label.law; infer_instance
      exact measurableSet_ac_hausdorff hq h
  have he : {y | Q.law μ y ≪ (μH[(m y : ℝ)] : Measure X)} =
      ⋃ k : ℕ, {y | m y = k} ∩ {y | Q.law μ y ≪ (μH[(k : ℝ)] : Measure X)} := by
    ext y
    simp
  rw [he]
  exact MeasurableSet.iUnion fun k => (measurableSet_eq_fun hm.1 measurable_const).inter (ht k)

/-- The conditional absolute continuity test commutes with ergodic decomposition. -/
theorem UnstablePartition.ac_iff (hQ : UnstablePartition d μ T Q)
    (ht : MeasurePreserving T μ μ) {m : X → ℕ} (hm : UnstableDimension d μ T m) :
    (∀ᵐ x ∂μ, UnstableAC d (ergodicComponentKernel μ T x) T) ↔
      ∀ᵐ y ∂μ, Q.law μ y ≪ (μH[(m y : ℝ)] : Measure X) := by
  have h := component_law (Q := Q) (T := T) (ae_component_eq_of_asymptotic (Q := Q) ht hQ.1)
  constructor
  · intro ha
    refine ae_of_ae_component T (hm.measurable_test Q) ?_
    filter_upwards [ha, h, hm.2.2, hQ.2] with x hx he hd hq
    filter_upwards [he, hd.2, (hd.1.test hq).mp hx] with y hy hm' hy'
    rwa [hy, hm']
  · intro ha
    have ha' : ∀ᵐ x ∂μ, ∀ᵐ y ∂ergodicComponentKernel μ T x,
        Q.law μ y ≪ (μH[(m y : ℝ)] : Measure X) := by
      apply Measure.ae_ae_of_ae_comp
      rwa [ergodicComponentKernel_comp_self]
    filter_upwards [ha', h, hm.2.2, hQ.2] with x hx he hd hq
    apply (hd.1.test hq).mpr
    filter_upwards [he, hd.2, hx] with y hy hm' hy'
    rwa [hy, hm'] at hy'

end LedrappierYoung
