import LedrappierYoung.MarkerGrid
import LedrappierYoung.MarkerDecay

/-!
# An observed past from finite windows on one compact block

The same observation cuts a neighborhood on fast leaves and forces
exponential contraction on its past fibres. No uniform bound on the
time between consecutive visits to the block is required.
-/

open MeasureTheory Set
open scoped NNReal

namespace LedrappierYoung

open Recurrent

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ X} {K : Set X}
    {r t a b : ℝ} {N m : ℕ} {π : X → Fin m → ℝ} {L L' P J : ℝ≥0}

/-- Mark a half-radius tube, then choose the mesh to pay for each
gap between visits. The clearance rate can be any `b > t`. -/
theorem TubeWindows.observation (H : TubeWindows T K r t a N) (hi : Ergodic T.symm μ)
    (hT : LipschitzWith L T) (hi' : LipschitzWith L' T.symm)
    (hπ : LipschitzWith P π) (hj : AntilipschitzWith J π) (hK : IsCompact K)
    (hμ : 0 < μ K) (hr : 0 < r) (ht : 0 < t) (ha : 0 < a) (hb : t < b) :
    ∃ w : X → ℕ × (Fin m → ℤ), Measurable w ∧ BoundedBranches T w ∧
      ClearPast μ T w univ b ∧ PastDecay μ T w a := by
  obtain ⟨G, hm, hg, htube, hclear⟩ :=
    marker_tube hi.toMeasurePreserving hi'.continuous hK hμ (half_pos hr) ht hb
  obtain ⟨ε, D, he, hd, hdecay⟩ := marker_decay hi hi' hm hg hr ht ha H htube
  obtain ⟨w, hw, hbr, hc, hmesh⟩ :=
    marker_grid hi hT hπ hj hm hg (ht.trans hb) hclear he hd
  exact ⟨w, hw, hbr, hc, hdecay w hmesh⟩

end LedrappierYoung
