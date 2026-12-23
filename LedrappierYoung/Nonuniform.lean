import SingleRate
import ConditionalDimension

/-!
# A single nonuniform expansion rate

The expansion observable need not be positive at each point. An inner radius must
work simultaneously at every time before the final refinement. Taking its running
minimum preserves the logarithmic rate, even for a sign-changing observable.
-/

open MeasureTheory Filter Set Metric ErgodicTheory.Entropy
open InvariantGraphs.PartitionBridge InvariantGraphs.RateBridge
open SmoothDynamics SmoothDynamics.Subordinate SmoothDynamics.GrowthTransport
open scoped Topology

namespace InvariantGraphs.Nonuniform

/-- A positive sequence of negative logarithmic rate admits a decreasing minorant
with the same rate. This controls all prefixes without assuming pointwise expansion. -/
theorem antitone_minorant {u : ℕ → ℝ} {a : ℝ}
    (hu : ∀ n, 0 < u n) (hr : HasRate u a) (ha : a < 0) :
    ∃ v : ℕ → ℝ, (∀ n, 0 < v n) ∧ Antitone v ∧ (∀ n, v n ≤ u n) ∧ HasRate v a := by
  have hex (n : ℕ) : ∃ j ≤ n, ∀ k ≤ n, u j ≤ u k := by
    obtain ⟨j, hj, hmin⟩ := (Finset.range (n+1)).exists_min_image u
      ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self _)⟩
    exact ⟨j, Nat.le_of_lt_succ (Finset.mem_range.mp hj), fun k hk =>
      hmin k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))⟩
  choose j hj hmin using hex
  have hle (n : ℕ) := hmin n n le_rfl
  refine ⟨fun n => u (j n), fun n => hu _, fun m n h => hmin n _ ((hj m).trans h),
    hle, Eventually.of_forall fun n => hu _, ?_⟩
  simp only [← div_eq_inv_mul]
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have hb0 := hb.trans ha
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((hr.tendsto_log_div.eventually_const_lt hb).and (eventually_gt_atTop 0))
    have hsmall : ∀ᶠ n : ℕ in atTop, ∀ i : Fin N, b < Real.log (u i) / n :=
      eventually_all.mpr fun i => (tendsto_natCast_atTop_atTop (R := ℝ) |>.const_div_atTop
        (Real.log (u i))).eventually_const_lt hb0
    filter_upwards [hsmall, eventually_gt_atTop 0] with n hs hn
    by_cases h : j n < N
    · exact hs ⟨j n, h⟩
    · obtain ⟨ht, hp⟩ := hN (j n) (le_of_not_gt h)
      exact (lt_div_iff₀ (Nat.cast_pos.mpr hn)).mpr
        ((mul_le_mul_of_nonpos_left (Nat.cast_le.mpr (hj n)) hb0.le).trans_lt
          ((lt_div_iff₀ (Nat.cast_pos.mpr hp)).mp ht))
  · intro b hb
    filter_upwards [hr.tendsto_log_div.eventually_lt_const hb] with n hn
    exact (div_le_div_of_nonneg_right (Real.log_le_log (hu _) (hle n))
      (Nat.cast_nonneg _)).trans_lt hn

variable {X Y : Type} [MetricSpace X] {T : X ≃ X} {φ K : X → ℝ}
    {D : ℕ → ℝ} {ε ρ χ : ℝ} {x : X} {a : X → Y}

/-- The local unstable set defined by backward closeness. -/
def plaque (T : X ≃ X) (ε : ℝ) (x : X) : Set X :=
  {y | ∀ k : ℕ, dist (T.symm^[k] x) (T.symm^[k] y) < ε}

/-- Compare distances along orbit segments on a single local unstable set.
The upper estimate includes the first iterate after the segment. No forward
estimate is required for pairs with unrelated pasts. -/
def Distortion (T : X ≃ X) (ε : ℝ) (φ K : X → ℝ) (D : ℕ → ℝ) (x : X) : Prop :=
  ∀ (n : ℕ) (y : X), T^[n] y ∈ plaque T ε (T^[n] x) →
    dist x y ≤ K x * D n * Real.exp (-birkhoffSum T φ n x) *
      dist (T^[n] x) (T^[n] y) ∧
    dist (T^[n+1] x) (T^[n+1] y) ≤
      K x * D (n+1) * Real.exp (birkhoffSum T φ (n+1) x) * dist x y

omit [MetricSpace X] in
private theorem scale_rate {F : X → X}
    (h : Tendsto (fun n => birkhoffAverage ℝ F φ n x) atTop (𝓝 χ)) :
    HasRate (fun n => Real.exp (-birkhoffSum F φ n x)) (-χ) := by
  refine ⟨Eventually.of_forall fun _ => Real.exp_pos _, ?_⟩
  simpa only [Real.log_exp, mul_neg, birkhoffAverage, smul_eq_mul] using h.neg

omit [MetricSpace X] in
private theorem reverse_sum (T : X ≃ X) (φ : X → ℝ) (x : X) (n : ℕ) :
    birkhoffSum T φ n (T.symm^[n] x) = birkhoffSum T.symm φ n (T.symm x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [birkhoffSum_succ_apply', birkhoffSum_succ_apply, Function.iterate_succ_apply',
      T.apply_symm_apply, ih, add_comm, ← Function.iterate_succ_apply,
      Function.iterate_succ_apply']

section Measure
variable [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- The distortion at the beginning of an orbit segment is evaluated along a
backward orbit. Log-integrability makes this loss subexponential. This gives
a uniform bound on each local unstable set, with a center-dependent prefactor. -/
theorem backward_contraction (hi : Ergodic T.symm μ)
    (hφ : Integrable φ μ) (hK : ∀ x, 0 < K x) (hlog : Integrable (Real.log ∘ K) μ)
    (hD : HasRate D 0) (hd : ∀ᵐ x ∂μ, Distortion T ε φ K D x)
    (hρ : 0 < ρ) (hexp : -(∫ x, φ x ∂μ) < Real.log ρ) :
    ∀ᵐ x ∂μ, ∃ C : ℝ, 0 < C ∧ ∀ y ∈ plaque T ε x, ∀ n : ℕ,
      dist (T.symm^[n] x) (T.symm^[n] y) ≤ C * ρ ^ n * dist x y := by
  have hi' := hi.toMeasurePreserving
  have hback := hi'.quasiMeasurePreserving.ae
    (ErgodicTheory.tendsto_birkhoffAverage_ae_integral hi hφ)
  have hold := ae_all_iff.mpr fun n : ℕ => (hi'.iterate n).quasiMeasurePreserving.ae hd
  filter_upwards [hback, hold, ErgodicTheory.ae_tendsto_orbit_div_atTop_zero hi' hlog]
    with x hx hdist hk
  have hK' : HasRate (fun n => K (T.symm^[n] x)) 0 :=
    ⟨Eventually.of_forall fun _ => hK _, hk⟩
  have h := rate_div ((hK'.mul hD).mul (scale_rate hx)) (SingleRate.pow_rate hρ)
  rw [zero_add, zero_add] at h
  obtain ⟨B, hB⟩ := (h.tendsto_zero (sub_neg.mpr hexp)).bddAbove_range
  refine ⟨max 1 B, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro y hy n
  have he : Function.LeftInverse T T.symm := T.apply_symm_apply
  have hdx := hdist n n (T.symm^[n] y)
  rw [he.iterate n x, he.iterate n y, reverse_sum] at hdx
  apply (hdx hy).1.trans
  apply mul_le_mul_of_nonneg_right _ dist_nonneg
  exact (div_le_iff₀ (pow_pos hρ n)).mp ((hB (mem_range_self n)).trans (le_max_right _ _))

/-- The generated atom contains a relative neighborhood in the backward-close
plaque and lies in that plaque. Backward distances along the plaque have a
common exponential bound with a prefactor depending on the center. -/
def Subordinate (μ : Measure X) (T : X ≃ X) (ε ρ : ℝ) (l : X → Y) : Prop :=
  ∀ᵐ x ∂μ, ∃ δ : ℝ, 0 < δ ∧ plaque T ε x ∩ ball x δ ⊆ {y | l y = l x} ∧
    {y | l y = l x} ⊆ plaque T ε x ∧ ∃ C : ℝ, 0 < C ∧ ∀ y ∈ plaque T ε x, ∀ n : ℕ,
      dist (T.symm^[n] x) (T.symm^[n] y) ≤ C * ρ ^ n * dist x y

end Measure

private theorem same_past (hf : ∀ x y, a x = a y → dist x y < ε) {y : X}
    (h : past T a y = past T a x) : y ∈ plaque T ε x :=
  fun k => hf _ _ (congrFun h k).symm

private theorem inner {u : ℕ → ℝ} (hd : Distortion T ε φ K D x)
    (hf : ∀ x y, a x = a y → dist x y < ε) (hK : 0 < K x) (hD : ∀ n, 0 < D n)
    (hu : Antitone u) {δ : ℝ} {w : ℕ → ℝ}
    (hbound : ∀ n, u n ≤ δ * w n * Real.exp (-birkhoffSum T φ n x) / (K x * D n))
    (hclear : ∀ (n : ℕ) (y : X), dist (T^[n] x) y < δ * w n → a (T^[n] x) = a y)
    (n : ℕ) :
    ball x (u n) ∩ {y | past T a y = past T a x} ⊆
      {y | past T a (T^[n] y) = past T a (T^[n] x)} := by
  induction n with
  | zero => exact fun _ hy => hy.2
  | succ n ih =>
    rintro y ⟨hy, hpast⟩
    have hprev := ih ⟨ball_subset_ball (hu (Nat.le_succ n)) hy, hpast⟩
    have hs := (hd n y (same_past hf hprev)).2
    have hdist : dist (T^[n+1] x) (T^[n+1] y) < δ * w (n+1) := by
      apply hs.trans_lt
      have hxy : dist x y < u (n+1) := by rw [dist_comm]; exact mem_ball.mp hy
      have hpos := mul_pos hK (hD (n+1))
      apply (mul_lt_mul_of_pos_left (hxy.trans_le (hbound (n+1)))
        (mul_pos hpos (Real.exp_pos _))).trans_eq
      rw [mul_assoc, mul_left_comm, mul_div_cancel₀ _ hpos.ne', Real.exp_neg,
        mul_left_comm, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
    apply funext
    rintro (_ | k)
    · exact (hclear (n+1) _ hdist).symm
    · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', past_succ, past_succ]
      exact congrFun hprev k

private theorem min_rate {u v : ℕ → ℝ} {p : ℝ} (hu : HasRate u p) (hv : HasRate v p) :
    HasRate (fun n => min (u n) (v n)) p := by
  have hm := hu.2.min hv.2
  rw [min_self] at hm
  refine ⟨(hu.1.and hv.1).mono fun _ h => lt_min h.1 h.2, hm.congr' ?_⟩
  filter_upwards [hu.1, hv.1] with n h₁ h₂
  rcases le_total (u n) (v n) with h | h
  · rw [min_eq_left h, min_eq_left (mul_le_mul_of_nonneg_left
      (Real.log_le_log h₁ h) (by positivity : 0 ≤ (n : ℝ)⁻¹))]
  · rw [min_eq_right h, min_eq_right (mul_le_mul_of_nonneg_left
      (Real.log_le_log h₂ h) (by positivity : 0 ≤ (n : ℝ)⁻¹))]

/-- Orbitwise cylinder inclusions. The inner inclusion is relative to the
initial past, while the outer one holds in the ambient metric. -/
theorem cylinder_bounds (hd : Distortion T ε φ K D x) (hε : 0 < ε)
    (hf : ∀ x y, a x = a y → dist x y < ε) (hK : 0 < K x) (hD : ∀ n, 0 < D n)
    (hD' : HasRate D 0) (hχ : 0 < χ)
    (havg : Tendsto (fun n => birkhoffAverage ℝ T φ n x) atTop (𝓝 χ))
    {δ : ℝ} {w : ℕ → ℝ} (hδ : 0 < δ) (hw : ∀ n, 0 < w n) (hw' : HasRate w 0)
    (hc : ∀ (n : ℕ) (y : X), dist (T^[n] x) y < δ * w n → a (T^[n] x) = a y) :
    ∃ r s : ℕ → ℝ, HasRate r (-χ) ∧ HasRate s (-χ) ∧ ∀ n, r n ≤ s n ∧
      ball x (r n) ∩ {y | past T a y = past T a x} ⊆
        {y | past T a (T^[n] y) = past T a (T^[n] x)} ∧
      {y | past T a (T^[n] y) = past T a (T^[n] x)} ⊆ ball x (s n) := by
  let b (n : ℕ) := Real.exp (-birkhoffSum T φ n x)
  let u (n : ℕ) := δ * w n * b n / (K x * D n)
  let s (n : ℕ) := K x * D n * b n * ε
  have hb : HasRate b (-χ) := scale_rate havg
  have hKD := (hasRate_const hK).mul hD'
  have hu : HasRate u (-χ) := by
    simpa only [zero_add, sub_zero] using
      (rate_div (((hasRate_const hδ).mul hw').mul hb) hKD)
  have hs : HasRate s (-χ) := by
    simpa only [zero_add, add_zero] using (hKD.mul hb).mul (hasRate_const hε)
  have hp (n : ℕ) : 0 < u n :=
    div_pos (mul_pos (mul_pos hδ (hw n)) (Real.exp_pos _)) (mul_pos hK (hD n))
  obtain ⟨v, _, hv, hvu, hrate⟩ := antitone_minorant hp hu (neg_lt_zero.mpr hχ)
  refine ⟨_, s, min_rate hrate hs, hs, fun n => ⟨min_le_right _ _, ?_, ?_⟩⟩
  · exact (inter_subset_inter_left _ (ball_subset_ball (min_le_left _ _))).trans
      (inner hd hf hK hD hv hvu hc n)
  · intro y hy
    have hit := same_past hf hy
    rw [mem_ball, dist_comm]
    exact (hd n y hit).1.trans_lt (mul_lt_mul_of_pos_left (hit 0)
      (mul_pos (mul_pos hK (hD n)) (Real.exp_pos _)))

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]

/-- **One-rate entropy and dimension formula with nonuniform expansion.**
The logarithmic expansion `φ` is integrable and has positive mean. The distortion
factor is `K x * D n`, with log-integrable `K` and subexponential `D`. The
partition is constructed here. It generates modulo null sets, has entropy
equal to the KS entropy, and is subordinate to the backward-close plaques
with any prescribed rate strictly between the mean inverse rate and one. -/
theorem exists_exact (hT : Ergodic T μ) (hε : 0 < ε)
    (hφ : Integrable φ μ) (hχ : 0 < ∫ x, φ x ∂μ)
    (hK : ∀ x, 0 < K x) (hlog : Integrable (Real.log ∘ K) μ)
    (hD : ∀ n, 0 < D n) (hD' : HasRate D 0) (hd : ∀ᵐ x ∂μ, Distortion T ε φ K D x)
    (hexp : Real.exp (-(∫ x, φ x ∂μ)) < ρ) (hlt : ρ < 1) :
    ∃ (L : Label X) (h : ℝ), (h : EReal) = ksEntropy μ T ∧
      ObservationData μ T L h ∧ Subordinate μ T ε ρ L.l ∧
      ∀ᵐ x ∂μ, LedrappierYoung.Exact (L.law μ x) (h / ∫ z, φ z ∂μ) := by
  let χ := ∫ x, φ x ∂μ
  have hf := hT.toMeasurePreserving
  have hi := GeometricBound.inverse_measurable hf.measurable
  let e : X ≃ᵐ X := ⟨T, hf.measurable, hi⟩
  have hi' : Ergodic T.symm μ := Ergodic.symm (e := e) hT
  have hρ := (Real.exp_pos _).trans hexp
  obtain ⟨w, hw, _, hsum, hw0⟩ := SingleRate.exists_slow
  obtain ⟨k, a, ha, hdiam, hclear⟩ := SingleRate.both_times hf hi'.toMeasurePreserving
    hε hρ hlt hw hsum
  let L := pastLabel T hi ha
  let h := pastEntropy μ hf.measurable ha
  have hbounds : ∀ᵐ x ∂μ, ∃ r s : ℕ → ℝ, HasRate r (-χ) ∧ HasRate s (-χ) ∧
      ∀ n, r n ≤ s n ∧ ball x (r n) ∩ {y | L.l y = L.l x} ⊆
        ConditionalCylinder.atom T L.l x n ∧
      ConditionalCylinder.atom T L.l x n ⊆ ball x (s n) := by
    filter_upwards [hd, hclear, ErgodicTheory.tendsto_birkhoffAverage_ae_integral hT hφ]
      with x hx hc havg
    obtain ⟨δ, hδ, hwx⟩ := hc.1
    exact cylinder_bounds hx hε hdiam (hK x) hD hD' hχ havg hδ hw hw0 hwx
  obtain ⟨S, hS, hSm, hgood⟩ := hbounds.exists_measurable_mem
  have ho : ObservationData μ T L h := by
    refine past_observation hf.measurable hi ha hSm hS ?_
    intro x hx y _ heq
    obtain ⟨r, s, _, hs, hb⟩ := hgood x hx
    apply dist_le_zero.mp
    exact ge_of_tendsto' (hs.tendsto_zero (neg_lt_zero.mpr hχ)) fun n =>
      (mem_ball.mp ((hb n).2.2 (congrFun heq n).symm)).le.trans_eq' (dist_comm y x)
  refine ⟨L, h, (Terminal.terminal_observation hf hi ha ho).1, ho, ?_, ?_⟩
  · have hback := backward_contraction hi' hφ hK hlog hD' hd hρ
      ((Real.lt_log_iff_exp_lt hρ).mpr hexp)
    filter_upwards [hback, hclear] with x hx hc
    obtain ⟨δ, hδ, hb⟩ := hc.2
    obtain ⟨C, hC, hdist⟩ := hx
    refine ⟨δ / C, div_pos hδ hC, ?_, fun _ hy => same_past hdiam hy,
      C, hC, hdist⟩
    rintro y ⟨hy, hy'⟩
    have hxy : dist x y < δ / C := by rw [dist_comm]; exact mem_ball.mp hy'
    apply funext
    intro n
    apply Eq.symm
    apply hb n
    apply (hdist y hy n).trans_lt
    rw [mul_right_comm, mul_comm C]
    exact mul_lt_mul_of_pos_right ((lt_div_iff₀ hC).mp hxy) (pow_pos hρ _)
  · have hr : SetRates μ L χ h := by
      filter_upwards [hbounds, ConcreteEntropy.OneStep.rate hT L.meas ho.inc ho.step]
        with x hx hm
      obtain ⟨r, s, hr, hs, hb⟩ := hx
      exact ⟨r, s, ConditionalCylinder.atom T L.l x, hr, hs, hm,
        Eventually.of_forall fun n => ⟨(hb n).1, (hb n).2.1,
          inter_subset_left.trans (hb n).2.2⟩⟩
    exact SmoothDynamicsErgodic.exact_on_plaques L.meas (hr.dimension hχ)

omit [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure μ] in
/-- The one-step condition only concerns pairs in a single backward-close
plaque. It supplies both iterated estimates with distortion identically one. -/
theorem distortion_of_similarity (hT : MeasurePreserving T μ μ)
    (hsim : ∀ᵐ x ∂μ, ∀ y ∈ plaque T ε x,
      dist (T x) (T y) = Real.exp (φ x) * dist x y) :
    ∀ᵐ x ∂μ, Distortion T ε φ (fun _ => 1) (fun _ => 1) x := by
  filter_upwards [ae_all_iff.mpr fun n : ℕ =>
    (hT.iterate n).quasiMeasurePreserving.ae hsim] with x hx
  have hexact (n : ℕ) (y : X) (hy : T^[n] y ∈ plaque T ε (T^[n] x)) :
      dist (T^[n] x) (T^[n] y) = Real.exp (birkhoffSum T φ n x) * dist x y := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hprev : T^[n] y ∈ plaque T ε (T^[n] x) := by
        intro k
        simpa only [Function.iterate_succ_apply' (f := (T : X → X)),
          Function.iterate_succ_apply, T.symm_apply_apply] using hy (k+1)
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hx n _ hprev,
        ih hprev, birkhoffSum_succ_apply, Real.exp_add]
      ring
  intro n y hy
  constructor
  · rw [hexact n y hy, Real.exp_neg, one_mul, one_mul, inv_mul_cancel_left₀ (Real.exp_pos _).ne']
  · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hx n _ hy,
      hexact n y hy, birkhoffSum_succ_apply, Real.exp_add, one_mul, one_mul]
    exact le_of_eq (by ring)

/-- For a local similarity along the backward-close plaques the one-step
logarithmic ratio suffices. Positive mean expansion allows individual steps
to contract. The choice of half the mean exponent is only for subordination. -/
theorem exists_exact_of_similarity (hT : Ergodic T μ) (hε : 0 < ε)
    (hφ : Integrable φ μ) (hχ : 0 < ∫ x, φ x ∂μ)
    (hsim : ∀ᵐ x ∂μ, ∀ y ∈ plaque T ε x,
      dist (T x) (T y) = Real.exp (φ x) * dist x y) :
    ∃ (L : Label X) (h : ℝ), (h : EReal) = ksEntropy μ T ∧
      ObservationData μ T L h ∧ Subordinate μ T ε (Real.exp (-(∫ x, φ x ∂μ) / 2)) L.l ∧
      ∀ᵐ x ∂μ, LedrappierYoung.Exact (L.law μ x) (h / ∫ z, φ z ∂μ) := by
  have hd := distortion_of_similarity hT.toMeasurePreserving hsim
  exact exists_exact hT hε hφ hχ (fun _ => zero_lt_one) (integrable_const _)
    (fun _ => zero_lt_one) (hasRate_const zero_lt_one) hd
    (Real.exp_lt_exp.mpr (by linarith)) (Real.exp_lt_one_iff.mpr (by linarith))

end InvariantGraphs.Nonuniform
