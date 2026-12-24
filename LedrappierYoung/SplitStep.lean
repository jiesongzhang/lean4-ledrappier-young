import LedrappierYoung.ChartDecay
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A backward map in three blocks

The first block contracts fastest. The middle block will supply the
dimension increment. The last block includes all slower directions.
The last estimate controls the error when solving the last two blocks
using the inverse of their linear part.
-/

namespace LedrappierYoung

variable {S W U : Type} [NormedAddCommGroup S] [NormedAddCommGroup W]
    [NormedAddCommGroup U] [NormedSpace ℝ W] [NormedSpace ℝ U]

structure SplitStep (F : S × W × U → S × W × U) (B : (W × U) →L[ℝ] (W × U))
    (K : Set (S × W × U)) (r b a t κ R : ℝ) : Prop where
  fast : ∀ x ∈ K, ∀ y ∈ K, dist (F x).1 (F y).1 ≤ Real.exp (-r) * dist x y
  middle : ∀ x ∈ K, ∀ y ∈ K, dist (F x).2.1 (F y).2.1 ≤ Real.exp (-a) * dist x y
  lower : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ dist x.2.1 y.2.1 →
    dist x.2.1 y.2.1 ≤ Real.exp b * dist (F x).2.1 (F y).2.1
  slow : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ dist x.2.2 y.2.2 →
    dist x.2.2 y.2.2 ≤ Real.exp t * dist (F x).2.2 (F y).2.2
  inverse : ‖B‖ ≤ R
  error : ∀ x ∈ K, ∀ y ∈ K, dist (x.2 - B (F x).2) (y.2 - B (F y).2) ≤ κ * dist x y

end LedrappierYoung
