import LedrappierYoung.AmbientWindow
import LedrappierYoung.ClearAll
import LedrappierYoung.HyperbolicPair
import LedrappierYoung.TrackingDelay
import LedrappierYoung.Branching

/-!
# A finite alphabet under uniform contraction of close pasts

This gives a direct alternative to the return-time construction for
systems satisfying the uniform chord estimate. The observation can be
chosen before any Lyapunov cutoffs are specified.
-/

open MeasureTheory Set SmoothDynamics.Subordinate

namespace LedrappierYoung

open Recurrent

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ X}

theorem UniformPastContraction.observation (H : UniformPastContraction T)
    (ht : MeasurePreserving T μ μ) (hi : MeasurePreserving T.symm μ μ) :
    ∃ (m : ℕ) (w : X → Fin m → Bool) (s : ℝ), 0 < s ∧ Measurable w ∧
      BoundedBranches T w ∧ PastDecay μ T w s ∧
      ∀ b : ℝ, 0 < b → ClearPast μ T w univ b := by
  obtain ⟨r, s, C, hr, hs, hC, h⟩ := H
  obtain ⟨m, w, hw, hf, hc⟩ := exists_clear_all hr ht hi
  refine ⟨m, w, s, hs, hw, BoundedBranches.of_finite T w, ?_, ?_⟩
  · exact ⟨univ, fun _ => C, MeasurableSet.univ, .of_forall fun _ => trivial,
      measurable_const, fun _ => hC, fun x _ y hp =>
        h x y (fun n => (hf _ _ (congrFun hp n)).le)⟩
  · intro b hb
    filter_upwards [hc] with x hx
    obtain ⟨δ, hδ, he⟩ := hx b hb
    exact ⟨δ, hδ, fun y _ _ => he y⟩

end LedrappierYoung
