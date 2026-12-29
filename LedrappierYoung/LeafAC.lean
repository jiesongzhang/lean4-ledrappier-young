import LedrappierYoung.LeafPartition
import LedrappierYoung.CountableFibres
import Mathlib.MeasureTheory.Measure.MutuallySingular

/-!
# Absolute continuity and singularity for different leaf partitions

Inside almost every atom of the second label, the conditional law is
absolutely continuous with respect to a countable sum of conditional
laws of the first label. The representatives are chosen separately in
each atom. No measurability of this choice or finiteness assumption on
the reference measure is required.
-/

open MeasureTheory ProbabilityTheory Set InvariantGraphs
open SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalTower
open scoped ENNReal

namespace LedrappierYoung

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {L M : Label X}

/-- On a countable refinement the conditional law of the refined
atom is absolutely continuous with respect to the original law. -/
private theorem refinement_ac {Y : Set X} (hY : ∀ᵐ x ∂μ, x ∈ Y)
    (hc : ∀ᵐ x ∂μ, (M.l '' {y | y ∈ Y ∧ L.l y = L.l x}).Countable)
    (href : L.alg ≤ M.alg) :
    ∀ᵐ x ∂μ, M.law μ x ≪ L.law μ x := by
  have hp := positive_of_countable_fibres (L := L) (M := M) hY hc
  have hr := ae_restrict_fiber (μ := μ) (a := L.l) M.meas href
  filter_upwards [hp, hr] with x hx he
  have h : law μ M.l x ≪ (law μ L.l x).restrict {y | M.l y = M.l x} := by
    rw [he x]
    exact Measure.absolutelyContinuous_smul (ENNReal.toReal_pos_iff.mp hx).1.ne'
  exact h.trans Measure.restrict_le_self.absolutelyContinuous

/-- Any property inherited by absolutely continuous measures and
preserved by countable sums passes between labels that cut almost
every atom of one another into countably many pieces. -/
theorem countable_law_transfer {Y Z : Set X} {P : Measure X → Prop}
    (hY : ∀ᵐ x ∂μ, x ∈ Y) (hZ : ∀ᵐ x ∂μ, x ∈ Z)
    (hL : ∀ᵐ x ∂μ, (M.l '' {y | y ∈ Y ∧ L.l y = L.l x}).Countable)
    (hM : ∀ᵐ x ∂μ, (L.l '' {y | y ∈ Z ∧ M.l y = M.l x}).Countable)
    (hdown : ∀ {α β : Measure X}, α ≪ β → P β → P α)
    (hsum : ∀ {ι : Type} [Countable ι] (ν : ι → Measure X), (∀ i, P (ν i)) → P (Measure.sum ν))
    (hP : ∀ᵐ x ∂μ, P (L.law μ x)) : ∀ᵐ x ∂μ, P (M.law μ x) := by
  let J : Label X := ⟨L.Y × M.Y, inferInstance, inferInstance,
    fun x => (L.l x, M.l x), L.meas.prodMk M.meas⟩
  have halg : J.alg = L.alg ⊔ M.alg := MeasurableSpace.comap_prodMk L.l M.l
  have hj : ∀ᵐ x ∂μ, (J.l '' {y | y ∈ Y ∧ L.l y = L.l x}).Countable := by
    filter_upwards [hL] with x hx
    apply (hx.image (fun b => (L.l x, b))).mono
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨M.l y, ⟨y, hy, rfl⟩, Prod.ext hy.2.symm rfl⟩
  have hdom := refinement_ac (L := L) (M := J) hY hj (by rw [halg]; exact le_sup_left)
  have hbind := ae_bind_condExpKernel (μ := μ)
    (show M.alg ≤ J.alg by rw [halg]; exact le_sup_right) J.le
  have hgood := ae_ae_condExpKernel M.le (hZ.and (hP.and hdom))
  filter_upwards [hM, hbind, hgood, ae_same_label (μ := μ) M.meas] with x hc hb hg ha
  let I := L.l '' {y | y ∈ Z ∧ M.l y = M.l x ∧ P (L.law μ y)}
  have hI : I.Countable := by
    apply hc.mono
    apply image_mono
    exact fun _ hy => ⟨hy.1, hy.2.1⟩
  let : Countable I := hI.to_subtype
  have hrep (i : I) : ∃ y, L.l y = i.val ∧ P (L.law μ y) := by
    obtain ⟨y, hy, he⟩ := i.property
    exact ⟨y, he, hy.2.2⟩
  choose z hz hp using hrep
  let ν (i : I) := L.law μ (z i)
  refine hdown ?_ (hsum ν hp)
  refine Measure.AbsolutelyContinuous.mk ?_
  intro s hs hzero
  have hm := (condExpKernel μ J.alg).measurable.mono J.le le_rfl
  change condExpKernel μ M.alg x s = 0
  rw [← hb, Measure.bind_apply hs hm.aemeasurable]
  calc
    _ = ∫⁻ _y, (0 : ℝ≥0∞) ∂M.law μ x := by
      apply lintegral_congr_ae
      filter_upwards [hg, ha] with y hy hyM
      let i : I := ⟨L.l y, y, ⟨hy.1, hyM, hy.2.1⟩, rfl⟩
      have hle : L.law μ y ≪ ν i :=
        (L.constant μ y (z i) (hz i).symm).absolutelyContinuous
      exact hy.2.2 (Measure.absolutelyContinuous_sum_right (μs := ν) i hle hzero)
    _ = 0 := lintegral_zero

variable {T : X ≃ X} {χ : ℝ}

/-- At a fixed rate, any property of conditional measures stable under
absolute continuity and countable sums is independent of the leaf label. -/
theorem LeafPartition.law_iff (hL : LeafPartition μ T χ L) (hM : LeafPartition μ T χ M)
    {P : Measure X → Prop} (hdown : ∀ {α β : Measure X}, α ≪ β → P β → P α)
    (hsum : ∀ {ι : Type} [Countable ι] (ν : ι → Measure X), (∀ i, P (ν i)) → P (Measure.sum ν)) :
    (∀ᵐ x ∂μ, P (L.law μ x)) ↔ ∀ᵐ x ∂μ, P (M.law μ x) := by
  obtain ⟨Y, hY, hc⟩ := hL.countable hM
  obtain ⟨Z, hZ, hc'⟩ := hM.countable hL
  exact ⟨countable_law_transfer (L := L) (M := M) hY hZ hc hc' hdown hsum,
    countable_law_transfer (L := M) (M := L) hZ hY hc' hc hdown hsum⟩

/-- Absolute continuity relative to any fixed measure is independent
of the partition at a given leaf rate. -/
theorem LeafPartition.ac_iff (hL : LeafPartition μ T χ L) (hM : LeafPartition μ T χ M)
    (H : Measure X) :
    (∀ᵐ x ∂μ, L.law μ x ≪ H) ↔ ∀ᵐ x ∂μ, M.law μ x ≪ H :=
  hL.law_iff hM (P := fun ν => ν ≪ H) (fun h ha => h.trans ha)
    (fun _ h => Measure.absolutelyContinuous_sum_left h)

/-- The same independence holds for mutual singularity. In particular
the reference measure may be an ambient Hausdorff measure. -/
theorem LeafPartition.singular_iff (hL : LeafPartition μ T χ L) (hM : LeafPartition μ T χ M)
    (H : Measure X) :
    (∀ᵐ x ∂μ, L.law μ x ⟂ₘ H) ↔ ∀ᵐ x ∂μ, M.law μ x ⟂ₘ H :=
  hL.law_iff hM (P := fun ν => ν ⟂ₘ H)
    (fun h hs => hs.mono_ac h Measure.AbsolutelyContinuous.rfl)
    (fun _ h => Measure.MutuallySingular.sum_left.mpr h)

end LedrappierYoung
