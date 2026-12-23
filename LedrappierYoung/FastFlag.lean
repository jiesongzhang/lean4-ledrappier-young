import LedrappierYoung.FastPartition
import FiniteFlag

/-!
# A common increasing partition along a finite flag of fast sets

The input consists of backward orbit estimates. Neither labels nor factor maps
are part of the input. Every level is refined by the same finite future words,
so their conditional information rates can be compared directly.
-/

open MeasureTheory MeasurableSpace Metric Set Filter InvariantGraphs
open SmoothDynamics.Subordinate SmoothDynamics.GrowthTransport
open ErgodicTheory.Entropy InvariantGraphs.PartitionBridge

namespace LedrappierYoung.Fast

variable {X : Type} [MetricSpace X] {T : X ≃ X} {ε D : ℝ} {ρ : ℕ → ℝ} {q : ℕ}

/-- Level 1 is the fastest. The numbers ρ are cutoff scales for testing
membership. They need not be the sharp inverse expansion rates. -/
structure Scales (T : X ≃ X) (ε D : ℝ) (ρ : ℕ → ℝ) (q : ℕ) : Prop where
  nonempty : 1 ≤ q
  mesh : 0 < ε
  size : ε ≤ D
  pos : ∀ i, 1 ≤ i → i ≤ q → 0 < ρ i
  order : ∀ i j, 1 ≤ i → i ≤ j → j ≤ q → ρ i ≤ ρ j
  last : ρ q < 1
  gap : ∀ i, 1 ≤ i → i ≤ q → Gap T ε (ρ i) D

/-- Only needed to identify the endpoint with KS entropy. A proper
subflag can be constructed even in the presence of neutral directions. -/
def Full (T : X ≃ X) (ε D r : ℝ) : Prop :=
  ∀ x y, (∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] y) < ε) → Tube T r D x y

variable [MeasurableSpace X] [CompactSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {I : Type} [mI : MeasurableSpace I]
    [StandardBorelSpace I] [Fintype I] {a : X → I} {L : ℕ → Label X}

/-- Data retained from the construction, including the boundary clearance
for the future symbols. The past is shared by all levels. -/
structure Tower (μ : Measure X) (T : X ≃ X) (ε D : ℝ) (ρ : ℕ → ℝ)
    (q : ℕ) (a : X → I) (L : ℕ → Label X) : Prop where
  scales : Scales T ε D ρ q
  measurable : Measurable a
  fine : ∀ x y, a x = a y → dist x y < ε
  codes : ∀ i, 1 ≤ i → i ≤ q → Codes T a (ρ i) D (L i)
  subordinate : ∀ i, 1 ≤ i → i ≤ q → Subordinate μ T (ρ i) D (L i)
  clearance : ∀ᵐ x ∂μ, ∃ u : ℕ → ℝ, (∀ n, 0 < u n) ∧ HasRate u 0 ∧
    ∀ (n : ℕ) (y : X), dist (T^[n] x) y < u n → a (T^[n] x) = a y

/-- Simultaneous construction for every finite collection of cutoff rates. -/
theorem exists_tower (hT : MeasurePreserving T μ μ) (hi : Continuous T.symm)
    (s : Scales T ε D ρ q) :
    ∃ k : ℕ, ∃ a : X → Fin k → Bool, ∃ L : ℕ → Label X, Tower μ T ε D ρ q a L := by
  let e : X ≃ᵐ X := ⟨T, hT.measurable, hi.measurable⟩
  have hi' : MeasurePreserving T.symm μ μ := MeasurePreserving.symm e hT
  obtain ⟨w, hw, _, hsum, hw0⟩ := SingleRate.exists_slow
  obtain ⟨k, a, ha, hf, hclear⟩ := SingleRate.both_times hT hi' s.mesh
    (s.pos q s.nonempty le_rfl) s.last hw hsum
  have hex (i : ℕ) : ∃ M : Label X, 1 ≤ i → i ≤ q → Codes T a (ρ i) D M := by
    by_cases h : 1 ≤ i ∧ i ≤ q
    · obtain ⟨M, hM⟩ := exists_codes hi ha hf s.mesh s.size (s.pos i h.1 h.2)
        ((s.order i q h.1 h.2 le_rfl).trans s.last.le) (s.gap i h.1 h.2)
      exact ⟨M, fun _ _ => hM⟩
    · exact ⟨pastLabel T hi.measurable ha, fun hi hi' => (h ⟨hi, hi'⟩).elim⟩
  choose L hl using hex
  refine ⟨k, a, L, s, ha, hf, hl, fun i hi hi' =>
    (hl i hi hi').subordinate (s.mesh.trans_le s.size) (s.pos i hi hi')
      (s.order i q hi hi' le_rfl) (hclear.mono fun _ h => h.2), ?_⟩
  filter_upwards [hclear] with x hx
  obtain ⟨δ, hd, hb⟩ := hx.1
  exact ⟨fun n => δ * w n, fun n => mul_pos hd (hw n),
    by simpa using (hasRate_const hd).mul hw0, hb⟩

namespace Tower

variable (H : Tower μ T ε D ρ q a L)
include H

omit [CompactSpace X] [BorelSpace X] [StandardBorelSpace I] [Fintype I] [IsProbabilityMeasure μ] in
theorem step (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ q) (x y : X) :
    (L i).l (T x) = (L i).l (T y) ↔ a (T x) = a (T y) ∧ (L i).l x = (L i).l y :=
  (H.codes i hi hi').step H.fine H.scales.mesh H.scales.size (H.scales.pos i hi hi')
    ((H.scales.order i q hi hi' le_rfl).trans H.scales.last.le) (H.scales.gap i hi hi') x y

omit [CompactSpace X] [BorelSpace X] [StandardBorelSpace I] [Fintype I] [IsProbabilityMeasure μ] in
/-- Within a parent atom, all levels have identical future cylinder tests. -/
theorem word (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ q) (x y : X) (n : ℕ) :
    (L i).l (T^[n] x) = (L i).l (T^[n] y) ↔
      (L i).l x = (L i).l y ∧ ∀ j < n, a (T^[j+1] x) = a (T^[j+1] y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', H.step i hi hi', ih]
    constructor
    · rintro ⟨he, hx, hw⟩
      refine ⟨hx, fun j hj => ?_⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hl
      · simpa only [Function.iterate_succ_apply'] using he
      · exact hw j hl
    · rintro ⟨hx, hw⟩
      exact ⟨by simpa only [Function.iterate_succ_apply'] using hw n (Nat.lt_succ_self _),
        hx, fun j hj => hw j (Nat.lt_succ_of_lt hj)⟩

omit [StandardBorelSpace I] [Fintype I] [IsProbabilityMeasure μ] in
theorem nested (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ q) :
    (L j).alg ≤ (L i).alg :=
  (H.codes i hi (hij.trans hj)).nested (H.codes j (hi.trans hij) hj)
    (H.scales.mesh.trans_le H.scales.size).le (H.scales.pos i hi (hij.trans hj)).le
    (H.scales.order i j hi hij hj)

omit [Fintype I] [IsProbabilityMeasure μ] in
theorem terminal (hi : Measurable T.symm) (hfull : Full T ε D (ρ q)) : (L q).alg = pastAlg T a :=
  (H.codes q H.scales.nonempty le_rfl).terminal hi H.measurable H.fine hfull

/-- Actual one-step conditional entropies, all computed on a single partition. -/
theorem observation (ht : Measurable T) (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ q) :
    ObservationData μ T (L i)
      (condEntropy μ (L i).alg (symbol μ (H.measurable.comp ht)).cells) :=
  (H.codes i hi hi').observation ht H.measurable H.fine H.scales.mesh H.scales.size
    (H.scales.pos i hi hi') ((H.scales.order i q hi hi' le_rfl).trans_lt H.scales.last)
    (H.scales.gap i hi hi')

theorem endpoint (ht : MeasurePreserving T μ μ) (hfull : Full T ε D (ρ q)) :
    (condEntropy μ (L q).alg (symbol μ (H.measurable.comp ht.measurable)).cells : EReal) =
      ksEntropy μ T := by
  have hi := GeometricBound.inverse_measurable ht.measurable
  have hg := (H.observation ht.measurable q H.scales.nonempty le_rfl).gen
  rw [H.terminal hi hfull] at hg ⊢
  exact Terminal.pastEntropy_eq_ksEntropy ht hi H.measurable hg

/-- In the general comparison theorem only consecutive mass comparisons
remain to be proved. All partition and entropy hypotheses are discharged. -/
theorem formula_of_comparison (ht : Ergodic T μ) (hfull : Full T ε D (ρ q)) {χ : ℕ → ℝ}
    (hc : ∀ i, 1 ≤ i → i ≤ q → 0 < χ i)
    (hm : ∀ i, i < q → ∀ᵐ x ∂μ,
      RateBridge.Relative (χ (i+1)) (RateBridge.balls μ L i x) (RateBridge.balls μ L (i+1) x)
        (RateBridge.cylinder μ T L i x) (RateBridge.cylinder μ T L (i+1) x)) :
    ∃ δ : ℕ → ℝ, InvariantGraphs.LedrappierYoung.FlagFormula μ T L q χ δ := by
  have hf := ht.toMeasurePreserving.measurable
  have G : GeometricBound.Geometry μ T L q χ := by
    refine ⟨fun i hi hi' => (H.observation hf i hi hi').inc, ?_,
      ⟨I, mI, inferInstance, inferInstance, a, H.measurable,
        H.terminal (GeometricBound.inverse_measurable hf) hfull⟩, hm⟩
    intro i hi hi'
    exact ⟨univ, MeasurableSet.univ, ae_of_all _ fun _ => mem_univ _,
      ((H.codes i hi hi').separates (H.scales.pos i hi hi').le
        ((H.scales.order i q hi hi' le_rfl).trans_lt H.scales.last)).injOn⟩
  exact InvariantGraphs.LedrappierYoung.finite_flag G ht H.scales.nonempty hc
    fun i hi hi' => H.nested i (i+1) hi (Nat.le_succ _) hi'

end Tower
end LedrappierYoung.Fast
