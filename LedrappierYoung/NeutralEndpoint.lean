import LedrappierYoung.NeutralRecovery
import LedrappierYoung.NeutralWindow

/-!
# Full entropy across a neutral transverse direction

The entire observed past can be larger than a fast leaf. A generating
increasing label has full entropy as soon as neutral transverse charts
separate its classes within the past. The argument permits a countable
initial observation and does not assume that the observation generates.
-/

open MeasureTheory Set Filter ErgodicTheory.Entropy InvariantGraphs
open InvariantGraphs.PartitionBridge SmoothDynamics.Subordinate
open scoped Topology

namespace LedrappierYoung

variable {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ X} {L F : Label X} {h : ℝ} {m : ℕ}

/-- Only the generating label and the code dimension are fixed. Each
slope can use a different coarse label and a different finite alphabet. -/
theorem full_entropy_of_variable_windows (ht : Ergodic T μ) (hi : Measurable T.symm)
    (hf : ObservationData μ T F h)
    (H : ∀ p : ℝ, 0 < p → ∃ (L : Label X) (B : Block X) (V : Set X),
      MeasurableSet V ∧ (∀ᵐ x ∂μ, x ∈ V) ∧
      (∀ x ∈ V, ∀ y ∈ V, past T B.read x = past T B.read y → L.l x = L.l y) ∧
      Nonempty (WindowChart μ T L F m p)) :
    (h : EReal) = ksEntropy μ T := by
  refine le_antisymm (PartialEntropy.oneStep_le_ksEntropy F.le hf.inc ht.toMeasurePreserving
    hf.step) ?_
  have hcost (p : ℝ) (hp : 0 < p) : ksEntropy μ T ≤ ((h + p*m : ℝ) : EReal) := by
    obtain ⟨L, B, V, hv, hv', hb, ⟨G⟩⟩ := H p hp
    exact (G.resolves ht hp).ksEntropy_le ht.toMeasurePreserving hi hf G.measurable
      G.full G.separates B hv hv' hb
  have hlim : Tendsto (fun p : ℝ => ((h + p*m : ℝ) : EReal)) (𝓝[>] 0) (𝓝 (h : EReal)) := by
    have hcont : Continuous (fun p : ℝ => ((h + p*m : ℝ) : EReal)) :=
      EReal.continuous_coe_iff.mpr (by fun_prop)
    simpa using (hcont.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with p hp
  exact hcost p hp

/-- A transverse code at arbitrarily small positive rates closes the
entropy endpoint. No dimension formula at rate zero is needed. -/
theorem full_entropy_of_windows (ht : Ergodic T μ) (hi : Measurable T.symm)
    (hf : ObservationData μ T F h)
    (H : ∀ p : ℝ, 0 < p → Nonempty (WindowChart μ T L F m p))
    (B : Block X) {V : Set X} (hv : MeasurableSet V) (hv' : ∀ᵐ x ∂μ, x ∈ V)
    (hb : ∀ x ∈ V, ∀ y ∈ V, past T B.read x = past T B.read y → L.l x = L.l y) :
    (h : EReal) = ksEntropy μ T :=
  full_entropy_of_variable_windows (m := m) ht hi hf
    (fun p hp => ⟨L, B, V, hv, hv', hb, H p hp⟩)

/-- A geometric sufficient condition for the last positive level,
with subexponential distortion in the transverse coordinates. -/
theorem NeutralCharts.endpoint [MetricSpace X] {I : Type}
    [MeasurableSpace I] [StandardBorelSpace I] [Countable I] {a : X → I}
    (ht : Ergodic T μ) (hi : Ergodic T.symm μ)
    (ha : Measurable a) (hb : BoundedBranches T a) (hf : ObservationData μ T F h)
    (H : NeutralCharts μ T (pastLabel T hi.measurable ha) F m) :
    (h : EReal) = ksEntropy μ T := by
  obtain ⟨B, _, _, V, hv, hv', hr⟩ := hb.finite_past ht.measurable hi ha
  have hback (x y) (he : past T a (T x) = past T a (T y)) : past T a x = past T a y := by
    funext n
    simpa only [past_succ] using congrFun he (n+1)
  exact full_entropy_of_windows ht hi.measurable hf (fun _ hp => H.window hback hp)
    B hv hv' (fun x hx y _ => hr x hx y)

end LedrappierYoung
