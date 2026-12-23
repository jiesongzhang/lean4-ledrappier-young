import LedrappierYoung.FastFlag
import LedrappierYoung.Distortion

/-!
# The first dimension increment on a proper fast plaque

All labels use the same next symbol. This permits both the cylinder test
and the one-step logarithmic error to be restricted to the fastest tube.
Its cutoff ρ need not equal exp(-χ). No ambient expansion estimate is used.
-/

open MeasureTheory Metric Set Filter InvariantGraphs InvariantGraphs.Nonuniform
open InvariantGraphs.RateBridge SmoothDynamics.GrowthTransport
open SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalCylinder
open SmoothDynamics.LocalDimension
open scoped Topology

namespace LedrappierYoung.Fast.Tower

variable {X I : Type} [MetricSpace X] [MeasurableSpace X] [CompactSpace X] [BorelSpace X]
    [MeasurableSpace I] [StandardBorelSpace I] [Fintype I]
    {T : X ≃ X} {ε D : ℝ} {ρ : ℕ → ℝ} {q : ℕ} {μ : Measure X} [IsProbabilityMeasure μ]
    {a : X → I} {L : ℕ → Label X} {φ : X → ℝ} {ω : ℝ → ℝ}
    (H : Tower μ T ε D ρ q a L)
include H

omit [Fintype I] [StandardBorelSpace I] in
/-- On a fine atom, the coarser cylinder has exactly the fine cylinder mass. -/
theorem common_cylinders (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ q) :
    ∀ᵐ x ∂μ, ∀ n : ℕ, ((L i).law μ x).real (atom T (L j).l x n) =
      mass μ T (L i).l x n := by
  filter_upwards [ae_same_label (μ := μ) (L i).meas] with x hx
  intro n
  apply measureReal_congr
  filter_upwards [hx] with y hy
  obtain ⟨hp, hb⟩ := (H.codes i hi (hij.trans hj) y x).mp hy
  have hj' : (L j).l y = (L j).l x :=
    (H.codes j (hi.trans hij) hj y x).mpr ⟨hp, hb.mono
      (H.scales.mesh.trans_le H.scales.size).le
      (H.scales.pos i hi (hij.trans hj)).le (H.scales.order i j hi hij hj)⟩
  simp only [atom, mem_ofPred_eq, H.word j (hi.trans hij) hj, H.word i hi (hij.trans hj),
    hy, hj']

omit [Fintype I] [StandardBorelSpace I] in
/-- The same coarse test has the appropriate conditional information rate
under every finer member of the tower. -/
theorem common_rate (ht : Ergodic T μ) (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ q)
    {h : ℝ} (ho : ObservationData μ T (L i) h) :
    ∀ᵐ x ∂μ, HasRate (fun n => ((L i).law μ x).real (atom T (L j).l x n)) (-h) := by
  filter_upwards [H.common_cylinders i j hi hij hj, ConcreteEntropy.OneStep.rate ht
    (L i).meas ho.inc ho.step] with x hx hy
  simpa only [hx] using hy

omit [Fintype I] [StandardBorelSpace I] in
/-- Inner and outer estimates on the first flag member. The
logarithmic expansion is required to be positive only on average. -/
theorem first_comparison (ht : Ergodic T μ) (hφ : Integrable φ μ)
    (hχ : 0 < ∫ x, φ x ∂μ) (hω : Modulus ω)
    (hf : ∀ᵐ x ∂μ, PairRatio T (Tube T (ρ 1) D) φ ω x) :
    ∀ᵐ x ∂μ, Relative (∫ z, φ z ∂μ) (balls μ L 0 x) (balls μ L 1 x)
      (cylinder μ T L 0 x) (cylinder μ T L 1 x) := by
  let r (n : ℕ) := D * (ρ 1)^n
  have hD := H.scales.mesh.trans_le H.scales.size
  have hq := H.scales.nonempty
  have hp := H.scales.pos 1 le_rfl hq
  have hl := (H.scales.order 1 q le_rfl hq le_rfl).trans_lt H.scales.last
  have hr (n : ℕ) : 0 < r n := mul_pos hD (pow_pos hp n)
  have hr' : Tendsto r atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hr⟩
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hl).const_mul D
  have hdis := distortion_of_relation (R := Tube T (ρ 1) D)
    (fun _ _ h => h.back hD.le hp.le hl.le) ht.toMeasurePreserving hω hr
    (ae_of_all μ (fun _ _ h => h)) hf
  have hc := H.codes 1 le_rfl hq
  have hA := loss_rate hω hr'
  filter_upwards [hdis, H.clearance, ErgodicTheory.tendsto_birkhoffAverage_ae_integral ht hφ,
    ae_same_label (μ := μ) (L 1).meas] with x hdx hu havg hs
  obtain ⟨u, hu, hu0, hu'⟩ := hu
  let A := loss ω r
  let b (n : ℕ) := Real.exp (-birkhoffSum T φ n x)
  have hb : HasRate b (-(∫ z, φ z ∂μ)) := by
    refine ⟨Eventually.of_forall fun _ => Real.exp_pos _, ?_⟩
    simpa only [b, Real.log_exp, mul_neg, birkhoffAverage, smul_eq_mul] using havg.neg
  have hpos (n : ℕ) : 0 < A n := Real.exp_pos _
  have hv (n : ℕ) : 0 < u n * b n / A n :=
    div_pos (mul_pos (hu n) (Real.exp_pos _)) (hpos n)
  obtain ⟨v, _, hvanti, hvle, hv0⟩ := antitone_minorant hv
    (by simpa only [zero_add, sub_zero] using rate_div (hu0.mul hb) hA)
    (neg_lt_zero.mpr hχ)
  have hin (n : ℕ) : ball x (v n) ∩ {y | (L 1).l y = (L 1).l x} ⊆
      atom T (L 1).l x n := by
    induction n with
    | zero => exact fun _ hy => hy.2
    | succ n ih =>
      rintro y ⟨hy, hy'⟩
      have hprev : (L 1).l (T^[n] y) = (L 1).l (T^[n] x) :=
        ih ⟨ball_subset_ball (hvanti (Nat.le_succ _)) hy, hy'⟩
      have hnext := (hdx n y ((hc _ _).mp hprev.symm).2).2
      have hd : dist x y < u (n+1) * b (n+1) / A (n+1) :=
        (dist_comm x y).trans_lt ((mem_ball.mp hy).trans_le (hvle _))
      have hnear : dist (T^[n+1] x) (T^[n+1] y) < u (n+1) := by
        apply hnext.trans_lt
        apply (mul_lt_mul_of_pos_left hd (mul_pos (hpos (n+1))
          (Real.exp_pos (birkhoffSum T φ (n+1) x)))).trans_eq
        change A _ * _ * (_ / A _) = _
        rw [mul_assoc, mul_left_comm, mul_div_cancel₀ _ (hpos _).ne']
        dsimp only [b]
        rw [Real.exp_neg, mul_left_comm, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
      have hsym := (hu' (n+1) _ hnear).symm
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at hsym
      change (L 1).l (T^[n+1] y) = (L 1).l (T^[n+1] x)
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (H.step 1 le_rfl hq _ _).mpr ⟨hsym, hprev⟩
  have hout (n : ℕ) : atom T (L 1).l x n ⊆ ball x (A n * b n * ε) := by
    intro y hy
    have hz := (hc _ _).mp (Eq.symm hy)
    rw [mem_ball, dist_comm]
    exact (hdx n y hz.2).1.trans_lt (mul_lt_mul_of_pos_left
      (H.fine _ _ (congrFun hz.1 0)) (mul_pos (hpos n) (Real.exp_pos _)))
  have := ((L 1).disintegration μ).finite x
  refine ⟨v, fun n => A n * b n * ε, fun _ => 1, hv0, ?_, hasRate_const zero_lt_one,
    Eventually.of_forall fun n => ?_, Eventually.of_forall fun n => ?_⟩
  · simpa only [zero_add, add_zero] using (hA.mul hb).mul (hasRate_const H.scales.mesh)
  · simp only [balls, RateBridge.cylinder, ↓reduceIte, Nat.one_ne_zero, one_mul, mul_one]
    exact measureReal_mono (μ := (L 1).law μ x) (hout n)
  · simp only [balls, RateBridge.cylinder, ↓reduceIte, Nat.one_ne_zero, one_mul, mul_one]
    have he : ((L 1).law μ x).real (ball x (v n)) =
        ((L 1).law μ x).real (ball x (v n) ∩ {y | (L 1).l y = (L 1).l x}) := by
      apply measureReal_congr
      filter_upwards [hs] with y hy using ⟨fun h => ⟨h, hy⟩, fun h => h.1⟩
    rw [he]
    exact measureReal_mono (μ := (L 1).law μ x) (hin n)


/-- Exact dimension on the first, possibly proper, fast plaque. No
conditional dimension, entropy increment or mass comparison is assumed. -/
theorem first_exact (ht : Ergodic T μ) (hφ : Integrable φ μ)
    (hχ : 0 < ∫ x, φ x ∂μ) (hω : Modulus ω)
    (hf : ∀ᵐ x ∂μ, PairRatio T (Tube T (ρ 1) D) φ ω x) :
    let h := ErgodicTheory.Entropy.condEntropy μ (L 1).alg
      (PartitionBridge.symbol μ (H.measurable.comp ht.measurable)).cells
    ∀ᵐ x ∂μ, InvariantGraphs.LedrappierYoung.Exact ((L 1).law μ x) (h / ∫ z, φ z ∂μ) := by
  intro h
  apply SmoothDynamicsErgodic.exact_on_plaques (L 1).meas
  have ho : ObservationData μ T (L 1) h :=
    H.observation ht.measurable 1 le_rfl H.scales.nonempty
  filter_upwards [H.first_comparison ht hφ hχ hω hf, cylinder_rate (L := L) ht
    (i := 1) le_rfl ho] with x hc hm
  have := ((L 1).disintegration μ).finite x
  have hu : HasExponent (balls μ L 0 x) 0 := by simp [HasExponent, balls]
  have hv : Monotone (balls μ L 1 x) := by
    unfold balls
    simp only [ Nat.one_ne_zero, ↓reduceIte]
    exact fun _ _ h => measureReal_mono (ball_subset_ball h)
  have h0 : HasRate (RateBridge.cylinder μ T L 0 x) (-(0:ℝ)) := by
    unfold RateBridge.cylinder
    simpa using hasRate_const (zero_lt_one : (0:ℝ) < 1)
  have hx := hc.next hχ hu hv h0 hm
  unfold balls at hx
  simpa [HasLocalDimension, Label.law, law, Label.alg] using hx

/-- The base comparison is a consequence of the one-step modulus.
The only remaining comparisons are genuinely transverse. -/
theorem formula_of_transverse (ht : Ergodic T μ) (hfull : Full T ε D (ρ q))
    (hφ : Integrable φ μ)
    (hω : Modulus ω) (hf : ∀ᵐ x ∂μ, PairRatio T (Tube T (ρ 1) D) φ ω x)
    {χ : ℕ → ℝ} (hc : ∀ i, 1 ≤ i → i ≤ q → 0 < χ i) (he : χ 1 = ∫ x, φ x ∂μ)
    (hm : ∀ i, 1 ≤ i → i < q → ∀ᵐ x ∂μ,
      Relative (χ (i+1)) (balls μ L i x) (balls μ L (i+1) x)
        (RateBridge.cylinder μ T L i x) (RateBridge.cylinder μ T L (i+1) x)) :
    ∃ δ : ℕ → ℝ, InvariantGraphs.LedrappierYoung.FlagFormula μ T L q χ δ := by
  apply H.formula_of_comparison ht hfull hc
  intro i hi
  cases i with
  | zero =>
    rw [Nat.zero_add, he]
    exact H.first_comparison ht hφ ((hc 1 le_rfl H.scales.nonempty).trans_eq he) hω hf
  | succ i => exact hm _ (Nat.succ_pos _) hi

end LedrappierYoung.Fast.Tower
