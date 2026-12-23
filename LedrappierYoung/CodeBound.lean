import LedrappierYoung.Blocks
import LedrappierYoung.Sandwich
import EntropyOrder
import FiniteFlag

/-!
# Entropy increments bounded by transverse codes

A finite observation can increase a conditional probability by at most its
alphabet size times a polynomial factor, eventually at almost every centre.
The bound holds on a single conull set for all measurable tests. In particular
the tests may be full cylinder sets with values in an uncountable label space.

A transverse code is useful when its forecast of the coarse cylinder retains
the likelihood under the fine label up to subexponential loss. Only one side
of that comparison is needed, and it may hold on a positive set of centres.
-/

open MeasureTheory ProbabilityTheory Filter Set
open SmoothDynamics.ConditionalTower SmoothDynamics.ConditionalPlaques
open SmoothDynamics.GrowthTransport
open InvariantGraphs
open scoped ENNReal Topology

namespace LedrappierYoung

variable {X : Type} [mX : MeasurableSpace X]

namespace Block

/-- A bound on cardinalities through any positive sequence of rate c.
This formulation accommodates polynomial factors and nonconverging growth. -/
def Budget (Q : ℕ → Block X) (c : ℝ) : Prop :=
  ∃ r : ℕ → ℝ, HasRate r c ∧ ∀ᶠ n : ℕ in atTop, (Fintype.card (Q n).I : ℝ) ≤ r n

variable [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {Y : Type} [mY : MeasurableSpace Y] {a : X → Y}

/-- The mass of a fixed event restricted to centres where its conditional
probability is below t is at most t. -/
private theorem small_cell (ha : Measurable a) {s : Set X} (hs : MeasurableSet s)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real (s ∩ {x | (law μ a x).real s < t}) ≤ t := by
  let E := {x | (law μ a x).real s < t}
  have hE : MeasurableSet[mY.comap a] E :=
    measurableSet_lt (measurable_condExpKernel hs).ennreal_toReal measurable_const
  have H : μ (s ∩ E) ≤ ENNReal.ofReal t := by
    calc
      _ = ∫⁻ x in E, condExpKernel μ (mY.comap a) x s ∂μ.trim ha.comap_le := by
        rw [← Measure.bind_apply hs (condExpKernel μ (mY.comap a)).aemeasurable,
          comp_restrict_trim ha.comap_le hE, Measure.restrict_apply hs]
      _ ≤ ∫⁻ _x in E, ENNReal.ofReal t ∂μ.trim ha.comap_le := by
        refine setLIntegral_mono measurable_const fun x hx => ?_
        rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
        exact ENNReal.ofReal_le_ofReal (le_of_lt hx)
      _ ≤ ∫⁻ _x, ENNReal.ofReal t ∂μ.trim ha.comap_le := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal t := by
        rw [lintegral_const, trim_measurableSet_eq _ MeasurableSet.univ, measure_univ, mul_one]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top H).trans_eq (ENNReal.toReal_ofReal ht)

/-- The exceptional probability for an alphabet of size m is at most m t. -/
theorem small_mass (ha : Measurable a) (U : Block X) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {x | U.mass a μ x < t} ≤ Fintype.card U.I * t := by
  let E i := {y | U.read y = i}
  let D i := E i ∩ {x | (law μ a x).real (E i) < t}
  calc
    _ ≤ μ.real (⋃ i, D i) :=
      measureReal_mono fun x hx => mem_iUnion.mpr ⟨U.read x, rfl, hx⟩
    _ ≤ ∑ i, μ.real (D i) := measureReal_iUnion_fintype_le D
    _ ≤ ∑ _i : U.I, t := Finset.sum_le_sum fun i _ =>
      small_cell ha (U.meas (measurableSet_singleton i)) ht
    _ = _ := by simp

/-- Observed transverse cells are eventually at least the inverse alphabet
size divided by a quadratic factor. -/
theorem ae_code_mass (ha : Measurable a) (Q : ℕ → Block X) :
    ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop,
      1 ≤ (((n : ℝ) + 1)^2 * Fintype.card (Q n).I) * (Q n).mass a μ x := by
  let C (n : ℕ) := ((n : ℝ) + 1)^2 * Fintype.card (Q n).I
  let bad (n : ℕ) := {x | (Q n).mass a μ x < 1 / C n}
  have hm (n : ℕ) : 0 < (Fintype.card (Q n).I : ℝ) := by
    obtain ⟨x, _⟩ := (ae_of_all μ fun _ => trivial).exists
    exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨(Q n).read x⟩)
  have hc (n : ℕ) : 0 < C n := mul_pos (by positivity) (hm n)
  have hs : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1)^2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  have hsum : (∑' n, μ (bad n)) ≠ ∞ := by
    refine ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (tsum_le_tsum fun n => ?_)
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (bad n))]
    apply ENNReal.ofReal_le_ofReal
    apply (small_mass (μ := μ) ha (Q n) (one_div_pos.mpr (hc n)).le).trans_eq
    unfold C
    have hn := hm n
    field_simp
  filter_upwards [ae_eventually_notMem hsum] with x hx
  exact hx.mono fun n hn => (div_le_iff₀' (hc n)).mp (le_of_not_gt hn)

variable [StandardBorelSpace Y]

/-- **Uniform comparison for finite codes.** At a typical centre the
conditional measure after revealing Q is dominated on every measurable
set by the original conditional measure times a controlled factor. -/
theorem ae_code_bound (ha : Measurable a) (Q : ℕ → Block X) :
    ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, ∀ s : Set X, MeasurableSet s →
      (condExpKernel μ ((Q n).info a) x).real s ≤
        (((n : ℝ) + 1)^2 * Fintype.card (Q n).I) * (law μ a x).real s := by
  have hle (n : ℕ) : mY.comap a ≤ (Q n).info a := by rw [info_eq]; exact le_sup_left
  have hi := ae_all_iff.mpr fun n => ae_real_inter_fiber (μ := μ) (a := a)
    (together_meas a ha (Q n)) (hle n)
  filter_upwards [ae_code_mass (μ := μ) ha Q, ae_same_label (μ := μ) ha, hi] with x hx hy hi'
  filter_upwards [hx] with n hn
  intro s hs
  have he : {y | (Q n).together a y = (Q n).together a x} =ᵐ[law μ a x] (Q n).cell x := by
    filter_upwards [hy] with y h
    simp [together, cell, h]
  have hi'' := hi' n s hs
  rw [measureReal_congr he] at hi''
  let C := ((n : ℝ) + 1)^2 * Fintype.card (Q n).I
  calc
    _ ≤ C * (Q n).mass a μ x * (law μ ((Q n).together a) x).real s :=
      le_mul_of_one_le_left measureReal_nonneg hn
    _ = C * (law μ a x).real (s ∩ {y | (Q n).together a y = (Q n).together a x}) := by
      rw [mul_assoc, hi'']
      rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_left) (by positivity)

end Block

variable [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {L F : Label X} {Q P : ℕ → Block X} {h k c : ℝ}

/-- A transverse code which predicts the observed word at the fine rate
bounds the information gain. These assumptions involve only finite words. -/
theorem entropy_gap_of_code_rate (hlf : L.alg ≤ F.alg) (hc : Block.Budget Q c)
    (hl : ∀ᵐ x ∂μ, HasRate (fun n => (P n).mass L.l μ x) (-h))
    (hf : ∀ᵐ x ∂μ, HasRate (fun n => (P n).mass F.l μ x) (-k))
    (hq : ∃ᶠ x in ae μ, HasRate (fun n => (P n).mass ((Q n).together L.l) μ x) (-k)) :
    0 ≤ h - k ∧ h - k ≤ c := by
  obtain ⟨r, hr, hcard⟩ := hc
  have hcomp := ae_likelihood (μ := μ) (I := fun n => (P n).I) (p := fun n => (P n).read)
    (fun n i => (P n).meas (measurableSet_singleton i))
    (A := fun _ => L.alg) (B := fun _ => F.alg) (fun _ => hlf) (fun _ => F.le)
  obtain ⟨x, hq', hl', hf', hcomp', hbound⟩ :=
    (hq.and_eventually (hl.and (hf.and (hcomp.and (Block.ae_code_bound L.meas Q))))).exists
  have hle := hl'.le_of_tempered hf' polynomial_loss_rate hcomp'
  have hge : -k ≤ c + -h := by
    apply hq'.le_of_tempered (hr.mul hl') polynomial_loss_rate
    filter_upwards [hbound, hcard] with n hn hn'
    have ht := hn ((P n).cell x) ((P n).meas (measurableSet_singleton _))
    rw [← mul_assoc]
    exact ht.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hn' (sq_nonneg _)) measureReal_nonneg)
  constructor <;> linarith

variable {T : X → X}

/-- For increasing labels, the tests can be the actual coarse cylinders.
The fine cylinder lies inside this test, so it suffices to retain even its
smaller likelihood. No finite common generator is required. -/
theorem entropy_gap_of_cylinder_prediction (ht : Ergodic T μ) (hlf : L.alg ≤ F.alg)
    (hl : ObservationData μ T L h) (hf : ObservationData μ T F k)
    (hc : Block.Budget Q c)
    (hp : ∃ᶠ x in ae μ, TemperedOver (SmoothDynamics.ConditionalCylinder.mass μ T F.l x)
      (fun n => (condExpKernel μ ((Q n).info L.l) x).real
        (SmoothDynamics.ConditionalCylinder.atom T L.l x n))) :
    0 ≤ h - k ∧ h - k ≤ c := by
  obtain ⟨r, hr, hcard⟩ := hc
  obtain ⟨x, ⟨w, hw, hpred⟩, hl', hf', hbound⟩ :=
    (hp.and_eventually ((ConcreteEntropy.OneStep.rate ht L.meas hl.inc hl.step).and
      ((ConcreteEntropy.OneStep.rate ht F.meas hf.inc hf.step).and
        (Block.ae_code_bound L.meas Q)))).exists
  have hcost := hw.mul polynomial_loss_rate
  rw [zero_add] at hcost
  have hge : -k ≤ c + -h := by
    apply hf'.le_of_tempered (hr.mul hl') hcost
    filter_upwards [hpred, hbound, hcard, hw.1] with n hn hb hcn hwn
    have ht' := hb _ (SmoothDynamics.ConditionalCylinder.measurableSet_atom
      ht.measurable L.meas x n)
    rw [mul_assoc, ← mul_assoc (((n : ℝ) + 1)^2)]
    exact hn.trans (mul_le_mul_of_nonneg_left (ht'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcn (sq_nonneg _)) measureReal_nonneg)) hwn.le)
  exact ⟨sub_nonneg.mpr (ObservationData.entropy_le ht.toMeasurePreserving hlf hf hl),
    by linarith⟩

open ErgodicTheory.Entropy InvariantGraphs.ConcreteEntropy InvariantGraphs.PartitionBridge

/-- Finite-time estimate. The residual term is the extra uncertainty in the
n-name when using the code instead of all the fine information. -/
theorem entropy_gap_finite (ht : MeasurePreserving T μ μ) (hlf : L.alg ≤ F.alg)
    (hl : ObservationData μ T L h) (hf : ObservationData μ T F k)
    (R : Observation (L.alg.comap T) μ) (U : Block X) (n : ℕ) :
    n * (condEntropy μ L.alg R.P.cells - k) ≤ Real.log (Fintype.card U.I) +
      (condEntropy μ (U.info L.l) (ksJoin ht R.P n).cells -
        condEntropy μ F.alg (ksJoin ht R.P n).cells) := by
  have hlo : (n : ℝ) * condEntropy μ L.alg R.P.cells ≤ condKsEntropySeq L.alg T R.P n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      exact (add_le_add ih le_rfl).trans (nextA L.le hl.inc ht R.P R.coarser n)
  rw [condKsEntropySeq_def ht R.P n] at hlo
  have hz : condEntropy μ (F.alg.comap T^[n]) (ksJoin ht R.P n).cells = 0 := by
    apply condEntropy_eq_zero_of_ae_measurable (shifted_le F.le ht n)
    intro f
    apply le_eventuallyMeasurableSpace
    rw [ksJoin_cells, ksJoinCells_apply]
    refine MeasurableSet.iInter fun j => ?_
    apply shifted_mono hf.inc (show (j : ℕ) + 1 ≤ n from j.isLt)
    change MeasurableSet[F.alg.comap (T^[(j : ℕ) + 1])] _
    rw [Function.iterate_succ', ← MeasurableSpace.comap_comp]
    have h : generatedSigmaAlgebra μ R.P ≤ F.alg.comap T :=
      R.coarser.trans (MeasurableSpace.comap_mono hlf)
    exact ⟨R.P.cells (f j), h _ (measurableSet_generatedSigmaAlgebra_cell R.P (f j)), rfl⟩
  have hu := revealLong F.le ht (MeasurableSpace.CountablyGenerated.comap F.l)
    hf.step.bound (ksJoin ht R.P n) n
  rw [hz, add_zero] at hu
  have hr := hlo.trans (reveal L.le (ksJoin ht R.P n) (symbol μ U.meas))
  have hi : generatedSigmaAlgebra μ (symbol μ U.meas) ⊔ L.alg = U.info L.l := by
    rw [symbol_alg, Block.info_eq, sup_comm]
  rw [hi] at hr
  let _ := (symbol μ U.meas).index_nonempty
  have hc := condEntropy_le_log_card L.le (symbol μ U.meas)
  linarith only [hr, hu, hc]

/-- Averaged criterion. For each finite one-step observation, a possibly
different family of codes can be used. It suffices that the residual
conditional entropy divided by block length tend to zero. Invariance alone
is enough for the argument. -/
theorem entropy_gap_of_code_residual (ht : MeasurePreserving T μ μ) (hlf : L.alg ≤ F.alg)
    (hl : ObservationData μ T L h) (hf : ObservationData μ T F k)
    (happrox : ∀ R : Observation (L.alg.comap T) μ, ∃ Q : ℕ → Block X, Block.Budget Q c ∧
      Tendsto (fun n : ℕ => (condEntropy μ ((Q n).info L.l) (ksJoin ht R.P n).cells -
        condEntropy μ F.alg (ksJoin ht R.P n).cells) / n) atTop (𝓝 0)) :
    0 ≤ h - k ∧ h - k ≤ c := by
  refine ⟨sub_nonneg.mpr (ObservationData.entropy_le ht hlf hf hl), sub_le_iff_le_add.mpr ?_⟩
  apply hl.step.2
  rintro _ ⟨R, rfl⟩
  obtain ⟨Q, ⟨r, hr, hcard⟩, hres⟩ := happrox R
  have hlim := hr.tendsto_log_div.add hres
  rw [add_zero] at hlim
  apply sub_le_iff_le_add.mp
  apply ge_of_tendsto hlim
  filter_upwards [hcard, eventually_gt_atTop 0] with n hn hn'
  have hpos : 0 < (Fintype.card (Q n).I : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr (symbol μ (Q n).meas).index_nonempty)
  rw [← add_div, le_div_iff₀' (Nat.cast_pos.mpr hn')]
  exact (entropy_gap_finite ht hlf hl hf R (Q n) n).trans
    (add_le_add (Real.log_le_log hpos hn) le_rfl)

end LedrappierYoung

namespace InvariantGraphs.LedrappierYoung

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ X} {L : ℕ → Label X}
    {q i m : ℕ} {χ δ : ℕ → ℝ} {Q : ℕ → _root_.LedrappierYoung.Block X}

/-- Between positive levels of a flag, transverse codes at cost m times
the new exponent bound the dimension increment by m. -/
theorem FlagFormula.increment_rank_of_codes (H : FlagFormula μ T L q χ δ)
    (ht : Ergodic T μ) (hi : 1 ≤ i) (hiq : i < q) (hχ : 0 < χ (i+1))
    (hlf : (L (i+1)).alg ≤ (L i).alg)
    (hc : _root_.LedrappierYoung.Block.Budget Q (χ (i+1) * m))
    (hp : ∃ᶠ x in ae μ, TemperedOver (SmoothDynamics.ConditionalCylinder.mass μ T (L i).l x)
      (fun n => (condExpKernel μ ((Q n).info (L (i+1)).l) x).real
        (SmoothDynamics.ConditionalCylinder.atom T (L (i+1)).l x n))) :
    0 ≤ δ (i+1) - δ i ∧ δ (i+1) - δ i ≤ (m : ℝ) := by
  have h := (_root_.LedrappierYoung.entropy_gap_of_cylinder_prediction ht hlf
    (H.observations (i+1) (Nat.succ_pos _) hiq) (H.observations i hi hiq.le) hc hp).2
  rw [H.step i hiq] at h
  exact ⟨H.nonneg i hiq, le_of_mul_le_mul_left h hχ⟩

end InvariantGraphs.LedrappierYoung
