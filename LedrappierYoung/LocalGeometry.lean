import LedrappierYoung.RecurrentFormula

/-!
# Geometric hypotheses before selecting the observation

Local tests use a prescribed radius at each backward iterate. Once a
partition has mesh below that radius, its past controls every local test.
Both the block estimates and the transverse coordinates restrict to the
new classes. The radius can be arbitrarily small.
-/

open Set MeasureTheory SmoothDynamics.Subordinate SmoothDynamics.FastLeaves

namespace LedrappierYoung.Recurrent

variable {X I : Type} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ X} {a : X → I} {q : ℕ} {τ χ : ℕ → ℝ} {U : Set X} {ρ : X → ℝ}
    {rank : ℕ → ℕ}

/-- A backward orbit stays inside the moving chart about the first point. -/
def Tracks (T : X ≃ X) (ρ : X → ℝ) (x y : X) : Prop :=
  ∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] y) ≤ ρ (T.symm^[n] x)

/-- The local test at zero is point equality. -/
def localPair (T : X ≃ X) (ρ : X → ℝ) (τ : ℕ → ℝ) (i : ℕ) : X → X → Prop :=
  if i = 0 then Eq else fun x y => Tracks T ρ x y ∧ y ∈ leaf T (τ i) x

/-- A sufficient set of hypotheses involving no partition or label.
The block estimates are one-step inequalities for chords in moving charts.
At the last level only one positive-measure block needs to identify all
backward tracking pairs as fast. -/
structure Geometry (μ : Measure X) (T : X ≃ X) (U : Set X) (ρ : X → ℝ)
    (q : ℕ) (τ χ : ℕ → ℝ) (rank : ℕ → ℕ) : Prop where
  measurable : MeasurableSet U
  full : ∀ᵐ x ∂μ, x ∈ U
  invariant : ∀ x, T x ∈ U ↔ x ∈ U
  nonempty : 1 ≤ q
  gap : ∀ i, 1 ≤ i → i ≤ q → max 0 (τ i) < χ i
  order : ∀ i, 1 ≤ i → i < q → τ (i+1) ≤ τ i
  charts : ∀ i, 1 ≤ i → i ≤ q → ∀ r : ℝ, max 0 (τ i) < r → r < χ i →
    ∃ (K : Set X) (C : ℝ), MeasurableSet K ∧ 0 < μ K ∧ 0 < C ∧
      ∀ x ∈ K, x ∈ U → ∀ y ∈ U, Tracks T ρ x y → y ∈ leaf T (τ i) x →
        ChartDecay T x y (τ i) r C
  terminal : ∃ K : Set X, MeasurableSet K ∧ 0 < μ K ∧
    ∀ x ∈ K, x ∈ U → ∀ y ∈ U, Tracks T ρ x y → y ∈ leaf T (τ q) x
  coordinates : ∀ i, i < q →
    LeafCoordinates μ T U (localPair T ρ τ (i+1)) (localPair T ρ τ i) (rank (i+1)) (χ (i+1))

private theorem restrict_coordinates {A B A' B' : X → X → Prop} {m : ℕ} {r : ℝ}
    (H : LeafCoordinates μ T U A B m r)
    (ha : ∀ x y, A' x y → A x y) (hb : ∀ x y, B' x y → B x y)
    (hboth : ∀ x y, A' x y → B x y → B' x y) :
    LeafCoordinates μ T U A' B' m r := by
  intro t ht
  obtain ⟨G, α, K, hα, hα', hm, hK, h⟩ := H t ht
  let G' : LeafChart μ T U A' B' m := {
    π := G.π
    measurable := G.measurable
    bounded := G.bounded
    constant := fun x hx y hy h => G.constant x hx y hy (hb _ _ h)
    domain := G.domain
    subset := G.subset
    full := G.full
    separates := fun x hx y hy h h' =>
      hboth _ _ h (G.separates x hx y hy (ha _ _ h) h')
    φ := G.φ
    ψ := G.ψ
    expansion := G.expansion
    radius := G.radius
    estimate := fun x hx y hy h => G.estimate x hx y hy (ha _ _ h) }
  refine ⟨G', α, K, hα, hα', hm, hK, ?_⟩
  filter_upwards [h] with x hx
  obtain ⟨k, hk, C, hc, hdist⟩ := hx
  exact ⟨k, hk, C, hc, fun y hy hy' h => hdist _ hy hy' (ha _ _ h)⟩

omit [MeasurableSpace X] in
theorem tracks_of_past (hf : ∀ x y, a x = a y → dist x y ≤ ρ x)
    {x y : X} (h : past T a x = past T a y) : Tracks T ρ x y :=
  fun n => hf _ _ (congrFun h n)

namespace Geometry
variable (G : Geometry μ T U ρ q τ χ rank)
include G

theorem data (hf : ∀ x y, a x = a y → dist x y ≤ ρ x) : Data μ T a U q τ χ := by
  refine ⟨G.measurable, G.full, G.invariant, G.gap, G.order, ?_⟩
  intro i hi hiq r hr hr'
  obtain ⟨K, C, hK, hk, hc, h⟩ := G.charts i hi hiq r hr hr'
  exact ⟨K, C, hK, hk, hc, fun x hx hu y hy hp hy' =>
    (h x hx hu y hy (tracks_of_past hf hp) hy').bound hy'⟩

theorem terminal_block (hf : ∀ x y, a x = a y → dist x y ≤ ρ x) :
    TerminalBlock μ T a U (τ q) := by
  obtain ⟨K, hK, hk, h⟩ := G.terminal
  exact ⟨K, hK, hk, fun x hx hu y hy hp => h x hx hu y hy (tracks_of_past hf hp)⟩

theorem observed_coordinates (hf : ∀ x y, a x = a y → dist x y ≤ ρ x) :
    Coordinates μ T a U q τ χ rank := by
  have h (i : ℕ) (x y : X) (hp : relation T a τ i x y) : localPair T ρ τ i x y := by
    cases i with
    | zero => exact hp
    | succ i => exact ⟨tracks_of_past hf hp.1, hp.2⟩
  intro i hi
  apply restrict_coordinates (G.coordinates i hi) (h _) (h _)
  intro x y hxy h'
  cases i with
  | zero => exact h'
  | succ i => exact ⟨hxy.1, h'.2⟩

end Geometry
end LedrappierYoung.Recurrent
