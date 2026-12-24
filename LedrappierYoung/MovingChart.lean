import LedrappierYoung.WeightedOrbit
import LedrappierYoung.SplitDistances

/-!
# Charts along the backward orbits of regular centres

A chart at time n reads physical points near the nth backward iterate.
The zero-time chart is shared on a patch. The chart changes at later
times, with a permitted distortion loss of rate η. Only the images of
small coordinate balls about the reference orbits need overlap.
-/

open MeasureTheory Metric Set

namespace LedrappierYoung

variable {X S W U : Type} [MetricSpace X]
    [NormedAddCommGroup S] [NormedAddCommGroup W] [NormedAddCommGroup U]
    [NormedSpace ℝ W] [NormedSpace ℝ U]

local notation "E" => S × W × U

/-- The chart domain is in the original space. The working set K for
the derivative estimates can be larger than its coordinate image. -/
structure MovingChart (X S W U : Type)
    [NormedAddCommGroup W] [NormedAddCommGroup U] [NormedSpace ℝ W] [NormedSpace ℝ U] where
  domain : X → ℕ → Set X
  read : X → ℕ → X → S × W × U
  K : X → ℕ → Set (S × W × U)
  F : X → ℕ → S × W × U → S × W × U
  B : X → ℕ → (W × U) →L[ℝ] (W × U)

namespace MovingChart

variable (G : MovingChart X S W U) (T : X ≃ X)

omit [MetricSpace X] [NormedAddCommGroup S] in
/-- The reference coordinates need not be zero. -/
noncomputable def centre (x : X) (n : ℕ) : E := G.read x n (T.symm^[n] x)

noncomputable def tube (g : ℝ) (x : X) (n : ℕ) : Set (E) :=
  closedBall (G.centre T x n) (scale (-g) n)

/-- Read the entire backward orbit of a comparison point in x's charts. -/
noncomputable def path (x y : X) (n : ℕ) : E := G.read x n (T.symm^[n] y)

def Inside (x y : X) : Prop := ∀ n : ℕ, T.symm^[n] y ∈ G.domain x n

variable [MeasurableSpace X] [MeasurableSpace S] [MeasurableSpace W] [MeasurableSpace U]

/-- Geometric and measurability conditions on the charts, separate
from their one-step derivative estimates. The equivalence in transition
only tests pairs where both coordinates lie in the relevant domains. -/
structure Atlas (A : Set X) (coarse : X → X → Prop) (g η M : ℝ) (C : X → ℝ) : Prop where
  patch : MeasurableSet A
  centre_meas : ∀ n, Measurable fun x => G.centre T x n
  map_meas : ∀ n, Measurable fun p : X × (S × W × U) => G.F p.1 n p.2
  inverse_meas : ∀ n, Measurable fun p : X × W × U => G.B p.1 n p.2
  distortion_meas : Measurable C
  size : 1 ≤ M
  distortion : ∀ x, M ≤ C x
  start : ∀ x ∈ A, ‖G.centre T x 0‖ ≤ 1
  shared : ∀ x ∈ A, ∀ y ∈ A, coarse x y → G.read x 0 = G.read y 0
  native : ∀ x ∈ A, G.Inside T x x
  image : ∀ x ∈ A, ∀ n, MapsTo (G.read x n) (G.domain x n) (G.K x n)
  covers : ∀ x ∈ A, ∀ n, G.tube T g x n ⊆ G.read x n '' G.domain x n
  overlap : ∀ x ∈ A, ∀ y ∈ A, coarse x y → ∀ n, ∀ z ∈ G.domain y n,
    G.read y n z ∈ G.tube T g y n → z ∈ G.domain x n
  transition : ∀ x ∈ A, ∀ n, ∀ z ∈ G.domain x n, ∀ w ∈ G.domain x (n+1),
    G.F x n (G.read x n z) = G.read x (n+1) w ↔ T.symm z = w
  read_bound : ∀ x ∈ A, ∀ n, ∀ u ∈ G.domain x n, ∀ v ∈ G.domain x n,
    dist (G.read x n u) (G.read x n v) ≤ C x * scale η n * dist u v
  inverse_bound : ∀ x ∈ A, ∀ n, ∀ u ∈ G.domain x n, ∀ v ∈ G.domain x n,
    dist u v ≤ M * scale η n * dist (G.read x n u) (G.read x n v)

/-- The fast rate r leaves room for the graph weight g. The middle
interval absorbs the two losses of chart distortion. -/
structure Estimates (A : Set X) (τ a b g η r κ R : ℝ) : Prop where
  slow_gap : τ < a
  middle_gap : a + η ≤ b - η
  fast_gap : b - η < g
  loss : 0 ≤ η
  weight : WeightGap g r κ R
  injective : ∀ x ∈ A, ∀ n, Function.Injective (G.B x n)
  step : ∀ x ∈ A, ∀ n, SplitStep (G.F x n) (G.B x n) (G.K x n)
    r (b-η) (a+η) (τ-η) κ R

end MovingChart
end LedrappierYoung
