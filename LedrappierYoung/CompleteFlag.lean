import LedrappierYoung.PartialFlag

/-!
# A complete entropy and dimension formula for a generating flag

Start the partial flag at point atoms. The normalized entropy increments
give the dimensions of all conditional laws and have individual rank
bounds. Separation of forward itineraries and the entropy identity at the
last level turn this partial formula into the full flag statement.
-/

open MeasureTheory InvariantGraphs InvariantGraphs.LedrappierYoung ErgodicTheory.Entropy
open SmoothDynamics.Subordinate SmoothDynamics.LocalDimension

namespace LedrappierYoung

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [CompactSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ X} {L : ℕ → Label X} {P : Block X}
    {q : ℕ} {rank : ℕ → ℕ} {χ : ℕ → ℝ}

/-- A common refinement symbol, geometric estimates on measurable pieces,
and the terminal entropy identity yield the complete formula, including
the bound by the transverse rank at every positive level. -/
theorem complete_flag_of_windows (ht : Ergodic T μ) (hq : 1 ≤ q) (h0 : L 0 = Fast.points X)
    (hend : (PartialEntropy.value (L q).alg μ T : EReal) = ksEntropy μ T)
    (hg : ∀ i, 1 ≤ i → i ≤ q → ∃ V : Set X, MeasurableSet V ∧ (∀ᵐ x ∂μ, x ∈ V) ∧
      Set.InjOn (fun x (n : ℕ) => (L i).l (T^[n] x)) V)
    (hn : ∀ i, i < q → (L (i + 1)).alg ≤ (L i).alg)
    (hp : ∀ i, i ≤ q → RefinesBy T (L i) P)
    (hc : ∀ i, i < q → 0 < χ (i + 1))
    (hs : ∀ i, i < q → ShrinksOnPieces μ T (L (i + 1)) (χ (i + 1)))
    (hb : ∀ i, i < q → WindowBound μ T (L (i + 1)) (L i) (rank (i + 1)) (χ (i + 1)))
    (hmesh : HasMesh X) :
    ∃ δ : ℕ → ℝ, FlagFormula μ T L q χ δ ∧
      ∀ i, i < q → δ (i + 1) - δ i ≤ (rank (i + 1) : ℝ) := by
  let h := flagEntropy μ T L
  have he (i : ℕ) (hi : 1 ≤ i) : h i = PartialEntropy.value (L i).alg μ T := by
    simp only [h, flagEntropy, dimProfile, GeometricBound.entropy, ite_eq_right (Nat.ne_of_gt hi)]
  have heq : (fun i => PartialEntropy.value (L i).alg μ T) = h := by
    funext i
    cases i with
    | zero =>
      rw [(hp 0 (Nat.zero_le _)).entropy ht.measurable, h0, Fast.points_alg,
        condEntropy_full_eq_zero]
      rfl
    | succ i => exact (he _ (Nat.succ_pos i)).symm
  have hd : ∀ᵐ x ∂μ, HasLocalDimension ((L 0).law μ x) x 0 := by
    rw [h0]
    exact points_dimension
  have hr := partial_flag_of_windows L χ rank ht hmesh hd hn
    (fun i hi => ⟨P, hp i hi.le, hp (i + 1) hi⟩) hc hs hb
  rw [heq] at hr
  obtain ⟨hbnd, htotal, hex⟩ := hr
  let γ (i : ℕ) := (h (i + 1) - h i) / χ (i + 1)
  let δ (i : ℕ) := ∑ j ∈ Finset.range i, γ j
  have diff (i : ℕ) : δ (i + 1) - δ i = γ i := by
    unfold δ
    rw [Finset.sum_range_succ, add_sub_cancel_left]
  have step (i : ℕ) (hi : i < q) : h (i + 1) - h i = χ (i + 1) * (δ (i + 1) - δ i) := by
    rw [diff]
    exact (mul_div_cancel₀ _ (hc i hi).ne').symm
  have obs (i : ℕ) (hi : 1 ≤ i) (hiq : i ≤ q) : ObservationData μ T (L i) (h i) := by
    obtain ⟨V, hV, hv, hinj⟩ := hg i hi hiq
    refine ⟨?_, generating_of_injOn ht.measurable (L i).meas hV hv hinj, ?_⟩
    · rw [(hp i hiq).refinement ht.measurable]
      exact le_sup_right
    · rw [he i hi, (hp i hiq).entropy ht.measurable]
      exact (hp i hiq).oneStep ht.measurable
  have endpoint : (h q : EReal) = ksEntropy μ T := by rw [he q hq, hend]
  have bounds (i : ℕ) (hi : i < q) :
      0 ≤ δ (i + 1) - δ i ∧ δ (i + 1) - δ i ≤ (rank (i + 1) : ℝ) := by
    rw [diff]
    exact hbnd i hi
  refine ⟨δ, ⟨by simp [δ], obs, endpoint, step, fun i hi => (bounds i hi).1,
    ?_, fun _ _ => rfl, ?_, ?_⟩, fun i hi => (bounds i hi).2⟩
  · rw [← endpoint]
    apply congrArg (fun t : ℝ => (t : EReal))
    simp only [diff]
    simpa only [show h 0 = 0 from rfl, sub_zero] using htotal
  · filter_upwards [hex] with x hx i _ hiq
    simpa only [zero_add] using hx i hiq
  · intro i hi hiq hlt
    apply ObservationData.transverse_nullSingletonClass ht (hn i hiq)
      (obs i hi hiq.le) (obs (i + 1) (Nat.succ_pos _) hiq)
    rw [← sub_pos, step i hiq]
    exact mul_pos (hc i hiq) (sub_pos.mpr hlt)

/-- Original one-step criterion, using the same proof. -/
theorem complete_flag (ht : Ergodic T μ) (hq : 1 ≤ q) (h0 : L 0 = Fast.points X)
    (hend : (PartialEntropy.value (L q).alg μ T : EReal) = ksEntropy μ T)
    (hg : ∀ i, 1 ≤ i → i ≤ q → ∃ V : Set X, MeasurableSet V ∧ (∀ᵐ x ∂μ, x ∈ V) ∧
      Set.InjOn (fun x (n : ℕ) => (L i).l (T^[n] x)) V)
    (hn : ∀ i, i < q → (L (i + 1)).alg ≤ (L i).alg)
    (hp : ∀ i, i ≤ q → RefinesBy T (L i) P)
    (hc : ∀ i, i < q → 0 < χ (i + 1))
    (hs : ∀ i, i < q → ShrinksOnPieces μ T (L (i + 1)) (χ (i + 1)))
    (hb : ∀ i, i < q → HolderBound μ T (L (i + 1)) (L i) (rank (i + 1)) (χ (i + 1)))
    (hmesh : HasMesh X) :
    ∃ δ : ℕ → ℝ, FlagFormula μ T L q χ δ ∧
      ∀ i, i < q → δ (i + 1) - δ i ≤ (rank (i + 1) : ℝ) := by
  refine complete_flag_of_windows ht hq h0 hend hg hn hp hc hs ?_ hmesh
  exact fun i hi => (hb i hi).windows ht (fun x y h => ((hp _ hi x y).mp h).2) (hc i hi)

end LedrappierYoung
