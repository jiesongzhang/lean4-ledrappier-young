import LedrappierYoung.ChartDecay

/-!
# Measurable Picard iteration on bounded sequences

A uniform distance estimate in the sequence index yields coordinatewise
convergence. The contraction factor can depend on the parameter and need
not be measurable. Only the iterates themselves enter the measurability proof.
-/

open Filter Set
open scoped Topology

namespace LedrappierYoung

variable {X E : Type} [MeasurableSpace X] [NormedAddCommGroup E] [CompleteSpace E]

private theorem picard_limit (F : (ℕ → E) → ℕ → E)
    (hb : ∀ u : ℕ → E, (∀ n, ‖u n‖ ≤ 1) → ∀ n, ‖F u n‖ ≤ 1)
    {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (hc : ∀ (u v : ℕ → E), (∀ n, ‖u n‖ ≤ 1) → (∀ n, ‖v n‖ ≤ 1) →
      ∀ r : ℝ, 0 ≤ r → (∀ n, dist (u n) (v n) ≤ r) → ∀ n, dist (F u n) (F v n) ≤ q * r) :
    ∃ w : ℕ → E, (∀ n, Tendsto (fun k => F^[k] 0 n) atTop (𝓝 (w n))) ∧
      (∀ n, ‖w n‖ ≤ 1) ∧ F w = w ∧
      ∀ v : ℕ → E, (∀ n, ‖v n‖ ≤ 1) → F v = v → v = w := by
  have hzero : ∀ n, ‖(0 : ℕ → E) n‖ ≤ 1 := by simp
  have bound (v : ℕ → E) (hv : ∀ n, ‖v n‖ ≤ 1) (k : ℕ) : ∀ n, ‖F^[k] v n‖ ≤ 1 := by
    induction k with
    | zero => exact hv
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hb _ ih
  have close (v : ℕ → E) (hv : ∀ n, ‖v n‖ ≤ 1) (k : ℕ) :
      ∀ n, dist (F^[k] 0 n) (F^[k] v n) ≤ q ^ k := by
    induction k with
    | zero => simpa using hv
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ']
      exact hc _ _ (bound _ hzero k) (bound _ hv k) _ (pow_nonneg hq _) ih
  have hlim (n : ℕ) : ∃ z : E, Tendsto (fun k => F^[k] 0 n) atTop (𝓝 z) := by
    apply cauchySeq_tendsto_of_complete
    refine cauchySeq_of_le_geometric q 1 hq' fun k => ?_
    rw [Function.iterate_succ_apply, one_mul]
    exact close (F 0) (hb _ hzero) k n
  choose w hw using hlim
  have hw₁ (n : ℕ) : ‖w n‖ ≤ 1 :=
    le_of_tendsto' (hw n).norm fun k => bound _ hzero k n
  have err (k n : ℕ) : dist (F^[k] 0 n) (w n) ≤ q ^ k := by
    refine le_of_tendsto' (tendsto_const_nhds.dist ((hw n).comp (tendsto_add_atTop_nat k))) ?_
    intro l
    change dist (F^[k] 0 n) (F^[l + k] 0 n) ≤ _
    rw [add_comm l k, Function.iterate_add_apply]
    exact close _ (bound _ hzero l) k n
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hq hq'
  refine ⟨w, hw, hw₁, ?_, ?_⟩
  · symm
    funext n
    apply dist_le_zero.mp
    refine le_of_tendsto_of_tendsto'
      (((hw n).comp (tendsto_add_atTop_nat 1)).dist tendsto_const_nhds)
      (hpow.comp (tendsto_add_atTop_nat 1)) ?_
    intro k
    change dist (F^[k + 1] 0 n) (F w n) ≤ q ^ (k + 1)
    rw [Function.iterate_succ_apply', pow_succ']
    exact hc _ _ (bound _ hzero k) hw₁ _ (pow_nonneg hq _) (err k) n
  · intro v hv hfix
    symm
    funext n
    apply dist_le_zero.mp
    refine le_of_tendsto_of_tendsto' ((hw n).dist tendsto_const_nhds) hpow fun k => ?_
    simpa only [Function.iterate_fixed hfix] using close v hv k n

variable [MeasurableSpace E] [BorelSpace E]

/-- A family of contractions of the closed unit ball of bounded sequences
admits a coordinatewise measurable fixed point, unique in that ball on `V`. -/
theorem sequence_picard [SecondCountableTopology E] {V : Set X} (hV : MeasurableSet V)
    (Φ : X → (ℕ → E) → ℕ → E)
    (hm : ∀ u : X → ℕ → E, (∀ n, Measurable fun x => u x n) →
      ∀ n, Measurable fun x => Φ x (u x) n)
    (hb : ∀ x ∈ V, ∀ u : ℕ → E, (∀ n, ‖u n‖ ≤ 1) → ∀ n, ‖Φ x u n‖ ≤ 1)
    (hc : ∀ x ∈ V, ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
      ∀ (u v : ℕ → E), (∀ n, ‖u n‖ ≤ 1) → (∀ n, ‖v n‖ ≤ 1) →
      ∀ r : ℝ, 0 ≤ r → (∀ n, dist (u n) (v n) ≤ r) →
        ∀ n, dist (Φ x u n) (Φ x v n) ≤ q * r) :
    ∃ w : X → ℕ → E, (∀ n, Measurable fun x => w x n) ∧
      ∀ x ∈ V, (∀ n, ‖w x n‖ ≤ 1) ∧ Φ x (w x) = w x ∧
        ∀ v : ℕ → E, (∀ n, ‖v n‖ ≤ 1) → Φ x v = v → v = w x := by
  classical
  have hiter (k : ℕ) : ∀ n, Measurable fun x => (Φ x)^[k] 0 n := by
    induction k with
    | zero => exact fun _ => measurable_const
    | succ k ih =>
      simp only [Function.iterate_succ_apply']
      exact hm _ ih
  have hlim (x : V) : ∃ w : ℕ → E,
      (∀ n, Tendsto (fun k => (Φ x)^[k] 0 n) atTop (𝓝 (w n))) ∧
      (∀ n, ‖w n‖ ≤ 1) ∧ Φ x w = w ∧
      ∀ v : ℕ → E, (∀ n, ‖v n‖ ≤ 1) → Φ x v = v → v = w := by
    obtain ⟨q, hq, hq', h⟩ := hc x x.property
    exact picard_limit (Φ x) (hb x x.property) hq hq' h
  choose w hw using hlim
  let W (x : X) : ℕ → E := if hx : x ∈ V then w ⟨x, hx⟩ else 0
  refine ⟨W, ?_, fun x hx => ?_⟩
  · intro n
    apply measurable_of_tendsto_metrizable (fun k => (hiter k n).indicator hV)
    refine tendsto_pi_nhds.mpr fun x => ?_
    by_cases hx : x ∈ V
    · simpa only [indicator_of_mem hx, W, dite_eq_left hx] using (hw ⟨x, hx⟩).1 n
    · simp only [indicator_of_notMem hx, W, dite_eq_right hx, Pi.zero_apply]
      exact tendsto_const_nhds
  · simpa only [W, dite_eq_left hx] using (hw ⟨x, hx⟩).2

end LedrappierYoung
