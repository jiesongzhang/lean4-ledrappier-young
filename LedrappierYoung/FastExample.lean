import LedrappierYoung.FastDimension
import ShiftModel

/-!
# The fast-set construction on a two-speed full shift

The time-one map advances the first sequence by two places and the
second by one. The two cutoff tests use exactly 1/4 and 1/2. We choose
a common mesh of 1/32 so the enlarged tests used in the construction
still imply backward closeness of the two factors. The labels are built
from the tubes before identifying the fast quotient with the slow factor.
-/

open MeasureTheory Filter InvariantGraphs InvariantGraphs.ShiftModel
open SmoothDynamics.Subordinate

namespace LedrappierYoung.Fast.ShiftExample

attribute [local instance] PiNat.metricSpace

abbrev system (A B : Type) := (square A).prodCongr (shift B)

noncomputable def rates (i : ℕ) : ℝ := if i = 1 then 1 / 4 else 1 / 2

variable {A B : Type} [TopologicalSpace A] [DiscreteTopology A]
    [TopologicalSpace B] [DiscreteTopology B]

omit [TopologicalSpace A] [DiscreteTopology A] [TopologicalSpace B] [DiscreteTopology B] in
private theorem backward (x : Space A × Space B) (n : ℕ) :
    (system A B).symm^[n] x = ((square A).symm^[n] x.1, (shift B).symm^[n] x.2) := by
  change (Prod.map (square A).symm (shift B).symm)^[n] x = _
  rw [Prod.map_iterate]
  rfl

variable {x y : Space A × Space B}

/-- A pair with close past contracts backwards at the slower rate. -/
theorem slow_contraction
    (h : ∀ n : ℕ, dist ((system A B).symm^[n] x) ((system A B).symm^[n] y) < 1/2) :
    y ∈ contracting (system A B) (1/2) x := by
  simp only [backward, Prod.dist_eq, max_lt_iff] at h
  have hf := square_contracts A x.1 y.1 (fun n => by
    simpa only [Prod.dist_eq, max_lt_iff] using (h n).1)
  have hs := shift_contracts B x.2 y.2 (fun n => by
    apply lt_trans _ (by norm_num : (1:ℝ)/2 < 1)
    simpa only [Prod.dist_eq, max_lt_iff] using (h n).2)
  intro n
  rw [backward, backward, Prod.dist_eq, Prod.dist_eq]
  exact max_le ((hf n).trans (mul_le_mul (le_max_left _ _)
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num) n)
    (by positivity) (le_max_of_le_left dist_nonneg)))
    ((hs n).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

/-- Any fixed finite tube constant at the faster speed forces equality
of the entire slow coordinate. -/
theorem slow_eq {D : ℝ} (h : Tube (system A B) (1/4) D x y) : x.2 = y.2 := by
  have bound (n : ℕ) : dist x.2 y.2 * (1/2 : ℝ)^n ≤
      dist ((shift B).symm^[n] x.2) ((shift B).symm^[n] y.2) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ', mul_left_comm]
      refine (mul_le_mul_of_nonneg_left ih (by norm_num)).trans ?_
      simpa only [Equiv.apply_symm_apply] using
        shift_forward ((shift B).symm ((shift B).symm^[n] x.2))
          ((shift B).symm ((shift B).symm^[n] y.2))
  apply dist_le_zero.mp
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ (1/4)/(1/2)) (by norm_num)).const_mul D
  rw [mul_zero] at ht
  refine ge_of_tendsto' ht fun n => ?_
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  have hn := h n
  rw [backward, backward, Prod.dist_eq] at hn
  exact (bound n).trans ((le_max_right _ _).trans hn)

/-- Given backward closeness, equality of slow coordinates suffices for
contraction at the faster rate. -/
theorem fast_contraction (he : x.2 = y.2)
    (h : ∀ n : ℕ, dist ((system A B).symm^[n] x) ((system A B).symm^[n] y) < 1/2) :
    y ∈ contracting (system A B) (1/4) x := by
  simp only [backward, Prod.dist_eq, max_lt_iff] at h
  exact (ProductGeometry.fast_contracting_iff (by norm_num : (0:ℝ) < 1/4)
    (by norm_num : (1:ℝ)/4 < 1/2) shift_forward).mpr
      ⟨square_contracts A x.1 y.1 (fun n => by
        simpa only [Prod.dist_eq, max_lt_iff] using (h n).1), he.symm⟩

private theorem close {D ρ : ℝ} (h : Tube (system A B) ρ D x y)
    (hD : D < 1/2) (hD' : 0 ≤ D) (hr : 0 ≤ ρ) (hlt : ρ ≤ 1) (n : ℕ) :
    dist ((system A B).symm^[n] x) ((system A B).symm^[n] y) < 1/2 :=
  (h n).trans_lt ((mul_le_of_le_one_right hD' (pow_le_one₀ hr hlt)).trans_lt hD)

private theorem of_contraction {D ρ : ℝ} (h : y ∈ contracting (system A B) ρ x)
    (hd : dist x y ≤ D) (hr : 0 ≤ ρ) : Tube (system A B) ρ D x y :=
  fun n => (h n).trans (mul_le_mul_of_nonneg_right hd (pow_nonneg hr _))

/-- Both buffer tests hold with a common mesh. -/
theorem scales (A B : Type) [TopologicalSpace A] [DiscreteTopology A]
    [TopologicalSpace B] [DiscreteTopology B] :
    Scales (system A B) (1/32) (1/32) rates 2 := by
  refine ⟨by decide, by norm_num, le_rfl, ?_, ?_, by norm_num [rates], ?_⟩
  · intro i _ _
    unfold rates
    split <;> norm_num
  · intro i j hi hij hj
    have hi' : i = 1 ∨ i = 2 := by omega
    have hj' : j = 1 ∨ j = 2 := by omega
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;>
      norm_num [rates] at *
  · intro i hi hi' x y hd ht
    rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
    · change Tube (system A B) (1/4) _ x y at ht
      exact of_contraction (fast_contraction (slow_eq ht)
        (close ht (by norm_num [rates]) (by norm_num [rates]) (by norm_num) (by norm_num)))
        hd (by norm_num [rates])
    · change Tube (system A B) (1/2) _ x y at ht
      exact of_contraction (slow_contraction
        (close ht (by norm_num [rates]) (by norm_num [rates]) (by norm_num) (by norm_num)))
        hd (by norm_num [rates])

/-- The slowest level sees the entire local unstable set. -/
theorem full (A B : Type) [TopologicalSpace A] [DiscreteTopology A]
    [TopologicalSpace B] [DiscreteTopology B] :
    Full (system A B) (1/32) (1/32) (rates 2) := by
  intro x y h
  exact of_contraction (slow_contraction (fun n => (h n).trans (by norm_num)))
    (h 0).le (by norm_num [rates])

/-- Time reversal exchanges the future and the reversed past. -/
private theorem shift_inverse (A : Type) [TopologicalSpace A] [DiscreteTopology A] :
    Continuous (shift A).symm := by
  have ht : LipschitzWith 2 (shift A) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_ofNat]
    linarith [shift_forward x y]
  exact continuous_swap.comp (ht.continuous.comp continuous_swap)

/-- On a fast tube the one-step ratio is exactly four. The enlarged
distance after that step still lies in the backward contraction range. -/
theorem log_ratio (hne : x ≠ y) (h : Tube (system A B) (1/4) (1/32) x y) :
    Real.log (dist (system A B x) (system A B y) / dist x y) = Real.log 4 := by
  have he := slow_eq h
  have hd : dist x y ≤ 1/32 := by simpa using h 0
  have hc := close h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have ha : dist x y = dist x.1 y.1 := by
    rw [Prod.dist_eq, he, dist_self, max_eq_left dist_nonneg]
  have hb : dist (system A B x) (system A B y) = dist (square A x.1) (square A y.1) := by
    rw [Prod.dist_eq]
    change max (dist (square A x.1) (square A y.1)) (dist (shift B x.2) (shift B y.2)) = _
    rw [he, dist_self, max_eq_left dist_nonneg]
  have hu := square_forward x.1 y.1
  have hcon := square_contracts A (square A x.1) (square A y.1) (by
    rintro (_ | n)
    · rw [Function.iterate_zero_apply, Function.iterate_zero_apply]
      linarith [ha]
    · rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      have hn := hc n
      rw [backward, backward, Prod.dist_eq, max_lt_iff] at hn
      exact hn.1) 1
  rw [Function.iterate_one, Equiv.symm_apply_apply, Equiv.symm_apply_apply, pow_one] at hcon
  apply congrArg Real.log
  apply (div_eq_iff (dist_pos.mpr hne).ne').mpr
  rw [ha, hb]
  linarith

variable [Fintype A] [Fintype B] [MeasurableSpace A] [MeasurableSpace B]
    [BorelSpace A] [BorelSpace B] [StandardBorelSpace A] [StandardBorelSpace B]
    {μ : Measure (Space A × Space B)} [IsProbabilityMeasure μ]
    {k : ℕ} {a : Space A × Space B → Fin k → Bool} {L : ℕ → Label (Space A × Space B)}

omit [Fintype A] [Fintype B] [BorelSpace A] [BorelSpace B] [StandardBorelSpace A]
    [StandardBorelSpace B] [IsProbabilityMeasure μ] in
/-- On every full past atom, equality of fast labels is equivalent to
equality of the entire slow sequence, in both time directions. -/
theorem labels (H : Tower μ (system A B) (1/32) (1/32) rates 2 a L) (x y : Space A × Space B) :
    ((L 2).l x = (L 2).l y ↔ past (system A B) a x = past (system A B) a y) ∧
    ((L 1).l x = (L 1).l y ↔ (L 2).l x = (L 2).l y ∧ x.2 = y.2) := by
  have hc (hp : past (system A B) a x = past (system A B) a y) (n : ℕ) :
      dist ((system A B).symm^[n] x) ((system A B).symm^[n] y) < 1/32 :=
    H.fine _ _ (congrFun hp n)
  have hfull : (L 2).l x = (L 2).l y ↔ past (system A B) a x = past (system A B) a y :=
    (H.codes 2 (by decide) le_rfl x y).trans
      ⟨And.left, fun hp => ⟨hp, full A B x y (hc hp)⟩⟩
  refine ⟨hfull, ?_⟩
  rw [H.codes 1 le_rfl (by decide) x y, hfull]
  refine and_congr_right fun hp => ⟨fun ht => slow_eq ht, fun he => ?_⟩
  exact of_contraction (fast_contraction he (fun n => (hc hp n).trans (by norm_num)))
    (hc hp 0).le (by norm_num [rates])

omit [StandardBorelSpace A] [StandardBorelSpace B] in
/-- The construction needs only a measure-preserving joining. -/
theorem exists_tower (ht : MeasurePreserving (system A B) μ μ) :
    ∃ k : ℕ, ∃ a : Space A × Space B → Fin k → Bool, ∃ L : ℕ → Label (Space A × Space B),
      Tower μ (system A B) (1/32) (1/32) rates 2 a L ∧
      ∀ x y, ((L 2).l x = (L 2).l y ↔ past (system A B) a x = past (system A B) a y) ∧
        ((L 1).l x = (L 1).l y ↔ (L 2).l x = (L 2).l y ∧ x.2 = y.2) := by
  have hi : Continuous (system A B).symm :=
    (((shift_inverse A).comp (shift_inverse A)).comp continuous_fst).prodMk
      ((shift_inverse B).comp continuous_snd)
  obtain ⟨k, a, L, H⟩ := LedrappierYoung.Fast.exists_tower ht hi (scales A B)
  exact ⟨k, a, L, H, labels H⟩

open InvariantGraphs.Nonuniform ErgodicTheory.Entropy

/-- The exact fast dimension for any tower in the example. This uses the
one-step ratio on the fast tube, without a rectangle mass assumption. -/
theorem first_exact (ht : Ergodic (system A B) μ)
    (H : Tower μ (system A B) (1/32) (1/32) rates 2 a L) :
    let h := condEntropy μ (L 1).alg
      (PartitionBridge.symbol μ (H.measurable.comp ht.measurable)).cells
    ∀ᵐ x ∂μ, InvariantGraphs.LedrappierYoung.Exact ((L 1).law μ x) (h / Real.log 4) := by
  have hω : Modulus (fun _ => 0) :=
    ⟨fun _ _ => le_rfl, fun _ _ _ _ _ => le_rfl, tendsto_const_nhds⟩
  have hp : 0 < ∫ _x, Real.log 4 ∂μ := by
    simpa using Real.log_pos (by norm_num : (1:ℝ) < 4)
  have hf : ∀ᵐ x ∂μ, PairRatio (system A B) (Tube (system A B) (rates 1) (1/32))
      (fun _ => Real.log 4) (fun _ => 0) x := by
    filter_upwards with x
    intro y ht hne
    rw [log_ratio hne ht, sub_self, abs_zero]
  simpa using H.first_exact ht (integrable_const (Real.log 4)) hp hω hf

/-- A concrete existence statement including the entropy of the joining,
the fast partial entropy and the conditional dimension realized on its plaques. -/
theorem shift_square (ht : Ergodic (system A B) μ) :
    ∃ k : ℕ, ∃ a : Space A × Space B → Fin k → Bool, ∃ L : ℕ → Label (Space A × Space B),
      Tower μ (system A B) (1/32) (1/32) rates 2 a L ∧
      (∀ x y, ((L 2).l x = (L 2).l y ↔ past (system A B) a x = past (system A B) a y) ∧
        ((L 1).l x = (L 1).l y ↔ (L 2).l x = (L 2).l y ∧ x.2 = y.2)) ∧
      ∃ h₁ h₂ : ℝ, ObservationData μ (system A B) (L 1) h₁ ∧
        ObservationData μ (system A B) (L 2) h₂ ∧
        (h₂ : EReal) = ksEntropy μ (system A B) ∧
        (∀ᵐ x ∂μ, InvariantGraphs.LedrappierYoung.Exact ((L 1).law μ x) (h₁ / Real.log 4)) := by
  obtain ⟨k, a, L, H, hr⟩ := exists_tower ht.toMeasurePreserving
  exact ⟨k, a, L, H, hr, _, _, H.observation ht.measurable 1 le_rfl (by decide),
    H.observation ht.measurable 2 (by decide) le_rfl, H.endpoint ht.toMeasurePreserving (full A B),
    first_exact ht H⟩

end LedrappierYoung.Fast.ShiftExample
