import LedrappierYoung.GeometricFlag

/-!
# A chart criterion at every level, including the fastest one

At level zero the fine label is the point itself. Its conditional word
probabilities and positive-radius ball masses equal one. Applying the
transverse comparison to this label avoids any two-sided bound on the
fastest secant expansion and gives an individual rank bound there too.
-/

open MeasureTheory Metric Set Filter InvariantGraphs ErgodicTheory.Entropy
open SmoothDynamics.ConditionalPlaques SmoothDynamics.GrowthTransport
open InvariantGraphs.RateBridge InvariantGraphs.LedrappierYoung
open InvariantGraphs.PartitionBridge

namespace LedrappierYoung.Fast

/-- The zero level consists of singleton atoms. -/
def points (X : Type) [MeasurableSpace X] [StandardBorelSpace X] : Label X :=
  ⟨X, inferInstance, inferInstance, id, measurable_id⟩

theorem points_alg {X : Type} [mX : MeasurableSpace X] [StandardBorelSpace X] :
    (points X).alg = mX := MeasurableSpace.comap_id

private theorem points_mass {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] :
    ∀ᵐ x ∂μ, ∀ s : Set X, x ∈ s → (law μ (points X).l x).real s = 1 := by
  filter_upwards [ae_same_label (μ := μ) (points X).meas] with x hx s hs
  have he : s =ᵐ[law μ (points X).l x] univ := by
    filter_upwards [hx] with y hy
    change y = x at hy
    subst y
    simp [hs]
  rw [measureReal_congr he]
  simp [measureReal_def, law]

namespace Tower

variable {X I : Type} [MetricSpace X] [MeasurableSpace X] [CompactSpace X] [BorelSpace X]
    [mI : MeasurableSpace I] [StandardBorelSpace I] [Fintype I] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : X ≃ X} {ε D : ℝ} {ρ : ℕ → ℝ} {q m : ℕ}
    {a : X → I} {L : ℕ → Label X} (H : Tower μ T ε D ρ q a L)
include H

/-- The first relative mass comparison follows from the same one-sided
estimates as all other increments. -/
theorem first_chart_comparison (ht : Ergodic T μ) {χ : ℝ} (hχ : 0 < χ)
    (hmesh : HasMesh X) (hsh : ShrinksOnPieces μ T (L 1) χ)
    (hb : HolderBound μ T (L 1) (points X) m χ) :
    ∀ᵐ x ∂μ, Relative χ (balls μ L 0 x) (balls μ L 1 x)
      (cylinder μ T L 0 x) (cylinder μ T L 1 x) := by
  let P : Block X := ⟨I, inferInstance, mI, inferInstance, a ∘ T, H.measurable.comp ht.measurable⟩
  have hq := H.scales.nonempty
  have hmass : ∀ᵐ x ∂μ, (fun n => (names ht.measurable P n).mass (points X).l μ x) =
      fun _ => 1 := by
    filter_upwards [points_mass (μ := μ)] with x hx
    exact funext fun n => hx ((names ht.measurable P n).cell x) rfl
  have hrel := hb.relative ht hχ hmesh hsh (by rw [points_alg]; exact (L 1).le) P
    (H.step 1 le_rfl hq) (by
      filter_upwards [hmass] with x hx
      rw [hx, points_alg, condEntropy_full_eq_zero, neg_zero]
      exact hasRate_const zero_lt_one)
  filter_upwards [hrel, hmass, points_mass (μ := μ), H.name_mass ht.measurable le_rfl hq]
    with x hx hw hp hn
  rw [hw, hn] at hx
  obtain ⟨r, s, c, hr, hs, hc, hu, hv⟩ := hx
  refine ⟨r, s, c, hr, hs, hc, ?_, ?_⟩
  · filter_upwards [hu, hr.1] with n h hn'
    rw [hp _ (mem_ball_self hn')] at h
    simpa only [balls, RateBridge.cylinder, Label.law, law, Label.alg, Nat.one_ne_zero, ↓reduceIte] using h
  · filter_upwards [hv, hs.1] with n h hn'
    rw [hp _ (mem_ball_self hn')] at h
    simpa only [balls, RateBridge.cylinder, Label.law, law, Label.alg, Nat.one_ne_zero, ↓reduceIte] using h

/-- A transverse chart with singleton fine fibres bounds the first entropy. -/
theorem first_chart_entropy (ht : Ergodic T μ) {χ : ℝ} (hχ : 0 ≤ χ)
    (hb : TransverseBound μ T (L 1) (points X) m χ) :
    flagEntropy μ T L 1 ≤ χ * m := by
  have hq := H.scales.nonempty
  have h := hb.entropy_gap ht hχ (symbol μ (H.measurable.comp ht.measurable)) (by
    rw [symbol_alg, sup_comm]
    exact ((H.codes _ le_rfl hq).refinement ht.measurable H.measurable H.fine H.scales.mesh
      H.scales.size (H.scales.pos _ le_rfl hq)
      ((H.scales.order _ q le_rfl hq le_rfl).trans H.scales.last.le)
      (H.scales.gap _ le_rfl hq)).ge)
  rw [points_alg, condEntropy_full_eq_zero, sub_zero] at h
  rw [H.flag_entropy_eq ht.measurable le_rfl hq]
  exact h

/-- A uniform criterion over all increments. At the first level the chart
only has to separate points of a plaque on the conull domain. The upper
bound on refined diameters and the Hölder control are both local to
measurable pieces. No conformality hypothesis is used. -/
theorem formula_of_charts (ht : Ergodic T μ) (hfull : Full T ε D (ρ q))
    {χ : ℕ → ℝ} (hc : ∀ i, 1 ≤ i → i ≤ q → 0 < χ i)
    (hmesh : HasMesh X) {rank : ℕ → ℕ}
    (hsh : ∀ i, 1 ≤ i → i ≤ q → ShrinksOnPieces μ T (L i) (χ i))
    (hb : ∀ i, i < q → HolderBound μ T (L (i+1))
      (if i = 0 then points X else L i) (rank (i+1)) (χ (i+1))) :
    ∃ δ : ℕ → ℝ, FlagFormula μ T L q χ δ ∧
      ∀ i, i < q → δ (i+1) - δ i ≤ (rank (i+1) : ℝ) := by
  have hq := H.scales.nonempty
  have h₁ := hc 1 le_rfl hq
  have hb₁ : HolderBound μ T (L 1) (points X) (rank 1) (χ 1) := hb 0 hq
  obtain ⟨δ, hδ⟩ := H.formula_of_comparison ht hfull hc (by
    intro i hi
    cases i with
    | zero => exact H.first_chart_comparison ht h₁ hmesh (hsh 1 le_rfl hq) hb₁
    | succ i =>
      exact H.transverse_comparison ht (Nat.succ_pos i) hi
        (hc _ (Nat.succ_pos _) hi) hmesh (hsh _ (Nat.succ_pos _) hi) (hb _ hi))
  refine ⟨δ, hδ, fun i hi => ?_⟩
  cases i with
  | zero =>
    apply le_of_mul_le_mul_left _ h₁
    rw [← hδ.step 0 hq, show flagEntropy μ T L 0 = 0 from rfl, sub_zero]
    exact H.first_chart_entropy ht h₁.le (hb₁.bound h₁)
  | succ i =>
    have hp := hc _ (Nat.succ_pos _) hi
    exact (H.transverse_rank ht (Nat.succ_pos i) hi hp hδ ((hb _ hi).bound hp)).2

end Tower
end LedrappierYoung.Fast
