import LedrappierYoung.UniversalRefinement
import LedrappierYoung.CountableFibres
import LedrappierYoung.ChartCompare
import ConditionalDimension

/-!
# Exact dimensions under countable changes of a partition

Compare two fixed measures on each overlap, using ball inequalities
at doubled radii. Countability is needed only within a single atom,
so no measurable enumeration of the pieces is required.
-/

open MeasureTheory Metric Filter Set InvariantGraphs InvariantGraphs.LedrappierYoung
open InvariantGraphs.RateBridge SmoothDynamics.GrowthTransport
open SmoothDynamics.LocalDimension SmoothDynamics.ConditionalTower
open SmoothDynamics.ConditionalPlaques SmoothDynamicsErgodic

namespace LedrappierYoung

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {d : ℝ}

section
variable [TopologicalSpace.SecondCountableTopology X]
    {α β : Measure X} [IsProbabilityMeasure α] [IsProbabilityMeasure β]

/-- Local dimension passes across any part of the second law which
is absolutely continuous with respect to the first. The measures
on the rest of the space need not be related. -/
theorem local_dimension_on_overlap {F : Set X}
    (hac : ∀ N : Set X, MeasurableSet N → α N = 0 → β (N ∩ F) = 0)
    (hd : ∀ᵐ x ∂α, HasLocalDimension α x d) :
    ∀ᵐ x ∂β, x ∈ F → HasLocalDimension β x d := by
  have hu := ae_mass_comparison α β (scale (-1)) (scale_pos _)
  have hv := ae_mass_comparison β α (scale (-1)) (scale_pos _)
  obtain ⟨N, hN, hm, hn⟩ := exists_measurable_superset_of_null (ae_iff.mp (hd.and hv))
  filter_upwards [hu, measure_eq_zero_iff_ae_notMem.mp (hac N hm hn)] with x hx havoid hxF
  have hgood : HasLocalDimension α x d ∧ ∀ᶠ n : ℕ in atTop,
      β.real (ball x (scale (-1) n)) ≤ ((n : ℝ) + 1)^2 * α.real (ball x (2 * scale (-1) n)) :=
    of_not_not fun h => havoid ⟨hN h, hxF⟩
  have hrel : Relative 1 (fun r => α.real (ball x r)) (fun r => β.real (ball x r))
      (fun _ => 1) (fun _ => 1) := by
    refine ⟨_, fun n => 2 * scale (-1) n, _, scale_rate (-1), ?_, polynomial_loss_rate, ?_, ?_⟩
    · simpa only [zero_add] using
        (hasRate_const (show (0 : ℝ) < 2 by norm_num)).mul (scale_rate (-1))
    · simpa only [mul_one] using hx
    · simpa only [mul_one] using hgood.2
  have hone : HasRate (fun _ => (1 : ℝ)) (-0) := by
    rw [neg_zero]
    exact hasRate_const zero_lt_one
  simpa only [sub_self, zero_div, add_zero] using hrel.next zero_lt_one hgood.1
    (fun _ _ h => measureReal_mono (ball_subset_ball h)) hone hone

/-- Exact dimensionality is inherited by an absolutely continuous probability. -/
theorem exact_of_absolutelyContinuous (hac : β ≪ α) (hd : Exact α d) : Exact β d := by
  have hlocal : ∀ᵐ x ∂β, HasLocalDimension β x d := by
    have h := local_dimension_on_overlap (α := α) (β := β) (F := univ)
      (fun _ _ hn => measure_mono_null inter_subset_left (hac hn)) hd.1
    exact h.mono fun x hx => hx (mem_univ x)
  exact ⟨hlocal, dimensions_of_exact hlocal⟩

end

omit [MetricSpace X] [BorelSpace X] in
private theorem ae_from_countable {ν : Measure X} {p : X → Prop} {I : Type}
    {l : X → I} {S : Set I} (hc : S.Countable)
    (h : ∀ᵐ y ∂ν, l y ∈ S ∧ ∀ᵐ z ∂ν, l z = l y → p z) :
    ∀ᵐ y ∂ν, p y := by
  have hall : ∀ᵐ y ∂ν, ∀ i ∈ S, (∀ᵐ z ∂ν, l z = i → p z) → l y = i → p y := by
    refine (ae_ball_iff hc).mpr ?_
    intro i _
    by_cases hi : ∀ᵐ z ∂ν, l z = i → p z
    · exact hi.mono fun _ hz _ => hz
    · exact ae_of_all _ fun _ hh => (hi hh).elim
  filter_upwards [hall, h] with y hy hy' using hy _ hy'.1 hy'.2 rfl

variable [CompactSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {L M : Label X}

/-- If almost every L-atom meets at most countably many M-atoms and
vice versa, modulo null sets, the two partitions have the same exact
conditional dimensions. No dynamics or regularity of the atoms is used. -/
theorem countable_dimension_transfer {Y Z : Set X}
    (hY : ∀ᵐ x ∂μ, x ∈ Y) (hZ : ∀ᵐ x ∂μ, x ∈ Z)
    (hL : ∀ᵐ x ∂μ, (M.l '' {y | y ∈ Y ∧ L.l y = L.l x}).Countable)
    (hM : ∀ᵐ x ∂μ, (L.l '' {y | y ∈ Z ∧ M.l y = M.l x}).Countable)
    (hd : ∀ᵐ x ∂μ, Exact (L.law μ x) d) :
    ∀ᵐ x ∂μ, Exact (M.law μ x) d := by
  let J : Label X := ⟨L.Y × M.Y, inferInstance, inferInstance,
    fun x => (L.l x, M.l x), L.meas.prodMk M.meas⟩
  have hj : ∀ᵐ x ∂μ, (J.l '' {y | y ∈ Y ∧ L.l y = L.l x}).Countable := by
    filter_upwards [hL] with x hx
    apply (hx.image (fun b => (L.l x, b))).mono
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨M.l y, ⟨y, hy, rfl⟩, Prod.ext hy.2.symm rfl⟩
  have hdom := domination_of_countable_fibres (L := L) (M := J) hY hj
    (fun _ _ h => congrArg Prod.fst h)
  have hchain := ae_real_inter_fiber (μ := μ) J.meas
    (Fast.algebra_le M.meas J.meas (fun _ _ h => congrArg Prod.snd h))
  have hgood := ae_ae_condExpKernel M.le (hdom.and (hchain.and hd))
  filter_upwards [hM, hgood, ae_ae_condExpKernel M.le hZ, ae_same_label (μ := μ) M.meas]
    with x hx hg hz hsame
  let : IsProbabilityMeasure (M.law μ x) := by unfold Label.law; infer_instance
  have hlocal : ∀ᵐ z ∂M.law μ x, HasLocalDimension (M.law μ x) z d := by
    apply ae_from_countable (l := L.l) hx
    filter_upwards [hg, hz, hsame] with y hy hyZ he
    refine ⟨⟨y, ⟨hyZ, he⟩, rfl⟩, ?_⟩
    obtain ⟨⟨c, hc, hle⟩, hres, hdim⟩ := hy
    let : IsProbabilityMeasure (L.law μ y) := by unfold Label.law; infer_instance
    let : IsProbabilityMeasure (J.law μ y) := by unfold Label.law; infer_instance
    have hlaw : M.law μ y = M.law μ x := law_eq_of_label_eq he
    have hac : ∀ N : Set X, MeasurableSet N → L.law μ y N = 0 →
        M.law μ x (N ∩ {z | J.l z = J.l y}) = 0 := by
      intro N hm hn
      have hzero : (J.law μ y).real N = 0 := by
        have h := hle N hm
        rw [measureReal_eq_zero_iff.mpr hn] at h
        exact le_antisymm (le_of_not_gt fun hp => (mul_pos hc hp).not_ge h) measureReal_nonneg
      rw [← measureReal_eq_zero_iff, ← hlaw]
      exact (hres N hm).trans (by change _ * (J.law μ y).real N = 0; rw [hzero, mul_zero])
    filter_upwards [local_dimension_on_overlap hac hdim.1, hsame] with z h hzM hzL
    exact h (Prod.ext hzL (hzM.trans he.symm))
  exact ⟨hlocal, dimensions_of_exact hlocal⟩

end LedrappierYoung
