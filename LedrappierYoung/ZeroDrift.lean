import LedrappierYoung.CoboundaryCost
import Mathlib.Dynamics.BirkhoffSum.Integrable
import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.Tactic.Ring

/-!
# One-sided recurrence for a zero-mean cocycle

Consider the negatives of the partial sums at visits to a positive
measure set. Either they are unbounded above, or their supremum is a
finite transfer function almost everywhere. In the latter case a
one-sided coboundary inequality is an equality by integration. Returns
to a set where the transfer function is bounded then give the claim.
-/

open MeasureTheory Filter Set

namespace LedrappierYoung

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} {B : Set X} {g : X → ℝ}

private theorem ae_visits (ht : Ergodic T μ) (hm : MeasurableSet B) (hp : 0 < μ B) :
    ∀ᵐ x ∂μ, ∃ᶠ n : ℕ in atTop, T^[n] x ∈ B := by
  let E := {x | ∃ n : ℕ, T^[n] x ∈ B}
  have hE : MeasurableSet E := by
    rw [show E = ⋃ n : ℕ, T^[n] ⁻¹' B by ext x; simp [E]]
    exact MeasurableSet.iUnion fun n => ht.measurable.iterate n hm
  have hi : T ⁻¹' E ≤ᵐ[μ] E := by
    filter_upwards with x hx
    obtain ⟨n, hn⟩ := hx
    exact ⟨n + 1, hn⟩
  have hhit : ∀ᵐ x ∂μ, ∃ n : ℕ, T^[n] x ∈ B := by
    rcases ht.ae_empty_or_univ_of_preimage_ae_le hE.nullMeasurableSet hi with h | h
    · have hz : μ E = 0 := (measure_congr h).trans measure_empty
      have hBE : B ⊆ E := fun _ hx => ⟨0, hx⟩
      exact (hp.ne' (measure_mono_null hBE hz)).elim
    · filter_upwards [h] with x hx using hx.mpr (mem_univ x)
  filter_upwards [ae_all_iff.mpr fun n : ℕ =>
    (ht.toMeasurePreserving.iterate n).quasiMeasurePreserving.ae hhit] with x hx
  refine frequently_atTop.mpr fun N => ?_
  obtain ⟨n, hn⟩ := hx N
  exact ⟨n + N, Nat.le_add_left N n, by rwa [Function.iterate_add_apply]⟩

/-- In the bounded case the supremum over visits satisfies an inequality,
which becomes an identity because the observable has integral zero. -/
private theorem recurrence_of_transfer (ht : Ergodic T μ) (hi : Integrable g μ)
    (h0 : (∫ x, g x ∂μ) = 0) (hm : MeasurableSet B) (hp : 0 < μ B)
    {u : X → ℝ} (hu : Measurable u) (hle : ∀ᵐ x ∂μ, u (T x) - u x ≤ g x) :
    ∀ᵐ x ∂μ, ∃ C : ℝ, ∃ᶠ n : ℕ in atTop, T^[n] x ∈ B ∧ birkhoffSum T g n x ≤ C := by
  let d (x : X) := u (T x) - u x
  have hd : Integrable d μ :=
    integrable_coboundary_of_le ht.toMeasurePreserving hi hu hle
  have hz : (∫ x, d x ∂μ) = 0 :=
    integral_zero_of_measurable_coboundary ht.toMeasurePreserving hd hu (ae_of_all _ fun _ => rfl)
  have he : ∀ᵐ x ∂μ, g x = d x := by
    have hnonneg : 0 ≤ᵐ[μ] fun x => g x - d x :=
      hle.mono fun _ h => sub_nonneg.mpr h
    have hzero := (integral_eq_zero_iff_of_nonneg_ae hnonneg (hi.sub' hd)).mp
      (by rw [integral_sub hi hd, h0, hz, sub_zero])
    exact hzero.mono fun _ h => sub_eq_zero.mp h
  let A (k : ℕ) := B ∩ {x | u x ≤ k}
  have hpos : ∃ k, 0 < μ (A k) := by
    by_contra h
    have hnull (k : ℕ) : μ (A k) = 0 := by
      by_contra hn
      exact h ⟨k, pos_iff_ne_zero.mpr hn⟩
    apply hp.ne'
    refine measure_mono_null ?_ (measure_iUnion_null hnull)
    intro x hx
    obtain ⟨k, hk⟩ := exists_nat_gt (u x)
    exact mem_iUnion.mpr ⟨k, hx, hk.le⟩
  obtain ⟨k, hk⟩ := hpos
  have hA : MeasurableSet (A k) := hm.inter (measurableSet_le hu measurable_const)
  filter_upwards [ae_visits ht hA hk, ae_all_iff.mpr fun n : ℕ =>
    (ht.toMeasurePreserving.iterate n).quasiMeasurePreserving.ae he] with x hr hx
  refine ⟨(k : ℝ) - u x, hr.mono fun n hn => ⟨hn.1, ?_⟩⟩
  calc
    birkhoffSum T g n x = ∑ j ∈ Finset.range n, (u (T^[j+1] x) - u (T^[j] x)) := by
      unfold birkhoffSum
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Function.iterate_succ_apply']
      exact hx j
    _ = u (T^[n] x) - u x := Finset.sum_range_sub (fun j => u (T^[j] x)) n
    _ ≤ _ := sub_le_sub hn.2 le_rfl

private theorem zero_drift_measurable (ht : Ergodic T μ) (hg : Measurable g)
    (hi : Integrable g μ) (h0 : (∫ x, g x ∂μ) = 0)
    (hm : MeasurableSet B) (hp : 0 < μ B) :
    ∀ᵐ x ∂μ, ∃ C : ℝ, ∃ᶠ n : ℕ in atTop, T^[n] x ∈ B ∧ birkhoffSum T g n x ≤ C := by
  classical
  let A (x : X) := {r : ℝ | ∃ n : ℕ, T^[n] x ∈ B ∧ r = -birkhoffSum T g n x}
  let D := {x | BddAbove (A x)}
  let E := {x | ∃ n : ℕ, T^[n] x ∈ B}
  let V (t : ℝ) := {x | ∃ r ∈ A x, t < r}
  have hV (t : ℝ) : MeasurableSet (V t) := by
    have he : V t = ⋃ n : ℕ, T^[n] ⁻¹' B ∩ {x | t < -birkhoffSum T g n x} := by
      ext x
      rw [mem_iUnion]
      constructor
      · rintro ⟨_, ⟨n, hn, rfl⟩, hr⟩
        exact ⟨n, hn, hr⟩
      · rintro ⟨n, hn, hr⟩
        exact ⟨_, ⟨n, hn, rfl⟩, hr⟩
    rw [he]
    exact MeasurableSet.iUnion fun n => (ht.measurable.iterate n hm).inter
      (measurableSet_lt measurable_const (measurable_birkhoffSum (n := n) ht.measurable hg).neg)
  have hD : MeasurableSet D := by
    have he : D = ⋃ k : ℕ, (V k)ᶜ := by
      ext x
      rw [mem_iUnion]
      constructor
      · rintro ⟨c, hc⟩
        obtain ⟨k, hk⟩ := exists_nat_gt c
        exact ⟨k, fun ⟨_, hr, ht'⟩ => ht'.not_ge ((hc hr).trans hk.le)⟩
      · rintro ⟨k, hk⟩
        exact ⟨k, fun ⦃r⦄ hr => le_of_not_gt fun h => hk ⟨r, hr, h⟩⟩
    rw [he]
    exact MeasurableSet.iUnion fun k => (hV k).compl
  have hshift (x : X) {r : ℝ} (hr : r ∈ A (T x)) : r - g x ∈ A x := by
    obtain ⟨n, hn, rfl⟩ := hr
    refine ⟨n + 1, hn, ?_⟩
    rw [birkhoffSum_succ_apply']
    ring
  have hforward : D ≤ᵐ[μ] T ⁻¹' D := by
    filter_upwards with x hx
    obtain ⟨c, hc⟩ := hx
    exact ⟨c + g x, fun ⦃r⦄ hr => sub_le_iff_le_add.mp (hc (hshift x hr))⟩
  rcases ht.ae_empty_or_univ_of_ae_le_preimage hD.nullMeasurableSet hforward with h | h
  · filter_upwards [h] with x hx
    refine ⟨0, ?_⟩
    intro hbad
    obtain ⟨N, hN⟩ := eventually_atTop.mp hbad
    have hnot : x ∉ D := fun hmem => hx.mp hmem
    apply hnot
    refine ⟨∑ j ∈ Finset.range N, |birkhoffSum T g j x|, ?_⟩
    rintro _ ⟨n, hn, rfl⟩
    rcases lt_or_ge n N with hlt | hge
    · exact (neg_le_abs _).trans
        (Finset.single_le_sum (fun j _ => abs_nonneg (birkhoffSum T g j x))
          (Finset.mem_range.mpr hlt))
    · have hpos : 0 < birkhoffSum T g n x := lt_of_not_ge fun he => hN n hge ⟨hn, he⟩
      exact (neg_nonpos.mpr hpos.le).trans (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hE : MeasurableSet E := by
    rw [show E = ⋃ n : ℕ, T^[n] ⁻¹' B by ext x; simp [E]]
    exact MeasurableSet.iUnion fun n => ht.measurable.iterate n hm
  have hne {x} (hx : x ∈ E) : (A x).Nonempty := by
    obtain ⟨n, hn⟩ := hx
    exact ⟨_, n, hn, rfl⟩
  let U := D ∩ E
  let u (x : X) := if x ∈ U then sSup (A x) else 0
  have hU : MeasurableSet U := hD.inter hE
  have hu : Measurable u := by
    refine measurable_of_Ioi fun t => ?_
    have he : u ⁻¹' Ioi t = U ∩ V t ∪ (Uᶜ ∩ (fun _ : X => (0 : ℝ)) ⁻¹' Ioi t) := by
      ext x
      by_cases hx : x ∈ U
      · simp [u, hx]
        exact lt_csSup_iff hx.1 (hne hx.2)
      · simp [u, hx]
    rw [he]
    exact (hU.inter (hV t)).union (hU.compl.inter (measurable_const measurableSet_Ioi))
  have ha : ∀ᵐ x ∂μ, x ∈ U := by
    filter_upwards [h, ae_visits ht hm hp] with x hx hr using ⟨hx.mpr (mem_univ x), hr.exists⟩
  apply recurrence_of_transfer ht hi h0 hm hp hu
  filter_upwards [ha, ht.toMeasurePreserving.quasiMeasurePreserving.ae ha] with x hx htx
  unfold u
  rw [ite_eq_left hx, ite_eq_left htx, sub_le_iff_le_add']
  exact csSup_le (hne htx.2) fun _ hr => sub_le_iff_le_add.mp (le_csSup hx.1 (hshift x hr))

/-- At almost every starting point there are arbitrarily late visits
to the given set with partial sums bounded above by a fixed constant. -/
theorem zero_drift {T : X ≃ᵐ X} (ht : Ergodic T μ) (hi : Integrable g μ)
    (h0 : (∫ x, g x ∂μ) = 0) (hm : MeasurableSet B) (hp : 0 < μ B) :
    ∀ᵐ x ∂μ, ∃ C : ℝ, ∃ᶠ n : ℕ in atTop, T^[n] x ∈ B ∧
      (∑ j ∈ Finset.range n, g (T^[j] x)) ≤ C := by
  have he := hi.aemeasurable.ae_eq_mk
  have hz := (integral_congr_ae he).symm.trans h0
  have hr := zero_drift_measurable ht hi.aemeasurable.measurable_mk (hi.congr he) hz hm hp
  filter_upwards [hr, ae_all_iff.mpr fun n : ℕ =>
    (ht.toMeasurePreserving.iterate n).quasiMeasurePreserving.ae he] with x hx hx'
  obtain ⟨C, hC⟩ := hx
  refine ⟨C, hC.mono fun n hn => ⟨hn.1, ?_⟩⟩
  refine Eq.trans_le ?_ hn.2
  unfold birkhoffSum
  exact Finset.sum_congr rfl fun j _ => hx' j

end LedrappierYoung
