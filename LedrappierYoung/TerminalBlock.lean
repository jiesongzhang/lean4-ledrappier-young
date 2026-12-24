import LedrappierYoung.Reset
import LedrappierYoung.RecurrentPlaques
import LedrappierYoung.PastEndpoint

/-!
# The entropy endpoint from a recurrent block

Suppose agreement of past symbols implies membership in the terminal leaf
for centres in a block of positive measure. A backward visit transports
this implication to a conull set. Shrinking of refined atoms then identifies
the terminal partial entropy with Kolmogorov–Sinai entropy.
-/

open MeasureTheory Filter Metric Set InvariantGraphs ErgodicTheory.Entropy
open SmoothDynamics.Subordinate SmoothDynamics.FastLeaves SmoothDynamics.PesinBlocks

namespace LedrappierYoung.Recurrent

variable {X I : Type} [MetricSpace X] [MeasurableSpace X]

/-- The past already determines the terminal leaf for regular centres in
a positive-measure block and comparison points in the regular set. -/
def TerminalBlock (μ : Measure X) (T : X ≃ X) (a : X → I) (U : Set X) (τ : ℝ) : Prop :=
  ∃ K : Set X, MeasurableSet K ∧ 0 < μ K ∧
    ∀ x ∈ K, x ∈ U → ∀ y ∈ U, past T a x = past T a y → y ∈ leaf T τ x

variable [CompactSpace X]

/-- For a negative cutoff every pair of points lies on the same leaf. -/
theorem TerminalBlock.of_negative (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X ≃ X) (a : X → I) (U : Set X) {τ : ℝ} (h : τ < 0) :
    TerminalBlock μ T a U τ := by
  refine ⟨univ, MeasurableSet.univ, by simp, fun x _ _ y _ _ => ?_⟩
  refine mem_iff_exp_bound.mpr ⟨0, h, diam (univ : Set X), diam_nonneg, ?_⟩
  refine Eventually.of_forall fun n => ?_
  rw [neg_zero, zero_mul, Real.exp_zero, mul_one]
  exact dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)

variable [BorelSpace X] [MeasurableSpace I] [StandardBorelSpace I] [Countable I]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ X} {a : X → I}
    {τ : ℝ} {E U : Set X} {L : Label X}

/-- Recurrence upgrades the terminal block condition to equality with the
past partition on a conull set, so the shrinking label realizes KS entropy. -/
theorem Codes.endpoint (H : Codes T a τ E L) (ht : Ergodic T μ) (hi : Ergodic T.symm μ)
    (ha : Measurable a) (hbr : BoundedBranches T a)
    (hE : MeasurableSet E) (he : ∀ᵐ x ∂μ, x ∈ E) (hs : E ⊆ U)
    (hiE : ∀ x, T x ∈ E ↔ x ∈ E) (htm : TerminalBlock μ T a U τ)
    {χ : ℝ} (hsh : Shrinks μ T L χ) (hc : 0 < χ) :
    (PartialEntropy.value L.alg μ T : EReal) = ksEntropy μ T := by
  obtain ⟨B, hnext, hfor, W, hW, hw, hdecode⟩ := hbr.finite_past ht.measurable hi ha
  obtain ⟨K, hK, hk, h⟩ := htm
  have back (x : X) (hx : x ∈ E) : T.symm x ∈ E := (hiE _).mp (by rwa [T.apply_symm_apply])
  have transport (n : ℕ) (x y : X) (hx : x ∈ E) (hy : y ∈ E)
      (hp : past T a x = past T a y) (hv : T.symm^[n] x ∈ K) : y ∈ leaf T τ x := by
    induction n generalizing x y with
    | zero => exact h x hv (hs hx) y (hs hy) hp
    | succ n ih =>
      exact mem_symm_apply_iff.mp (ih _ _ (back _ hx) (back _ hy)
        (funext fun j => congrFun hp (j + 1)) hv)
  let V := ⋃ n : ℕ, T.symm^[n] ⁻¹' K
  have hV : MeasurableSet V := MeasurableSet.iUnion fun n => (hi.measurable.iterate n) hK
  have hv : ∀ᵐ x ∂μ, x ∈ E ∩ V := by
    filter_upwards [he, ae_frequent_visits hi hK hk] with x hx hvisit
    exact ⟨hx, mem_iUnion.mpr hvisit.exists⟩
  have step (x y) : L.l (T x) = L.l (T y) ↔
      B.read (T x) = B.read (T y) ∧ L.l x = L.l y := by
    rw [H.step hiE]
    exact and_congr_left fun h => (hnext x y (congrFun (H.same_past x y h) 0)).symm
  refine past_endpoint ht B.meas ((hE.inter hV).inter hW) (hv.and hw)
    (fun x y h => hfor x y (H.same_past x y h)) ?_ step (separates_of_shrinks hsh hc)
  intro x hx y hy hp
  obtain ⟨n, hn⟩ := mem_iUnion.mp hx.1.2
  have hxy := hdecode x hx.2 y hp
  exact (H.on_core x hx.1.1 y hy.1.1).mpr ⟨hxy, transport n x y hx.1.1 hy.1.1 hxy hn⟩

end LedrappierYoung.Recurrent
