import LedrappierYoung.RecurrentCode

/-!
# Transverse coordinates for relations on a regular set

The geometric hypotheses refer only to the coarse and fine relations.
After both relations have been coded on a common invariant set, intersect
the chart domain and the Hölder pieces with that set to obtain a chart
for the labels. Singleton exceptional atoms preserve fine constancy.
-/

open MeasureTheory InvariantGraphs

namespace LedrappierYoung.Recurrent

variable {X : Type} [MetricSpace X] [MeasurableSpace X]

/-- A transverse coordinate before choosing labels. It is constant on
fine classes throughout `U`. Separation within a coarse class and the
expansion estimate need only hold on a conull subset of `U`. -/
structure LeafChart (μ : Measure X) (T : X ≃ X) (U : Set X)
    (coarse fine : X → X → Prop) (m : ℕ) where
  π : X → Fin m → ℝ
  measurable : Measurable π
  bounded : ∀ x, ‖π x‖ ≤ 1
  constant : ∀ x ∈ U, ∀ y ∈ U, fine x y → π x = π y
  domain : Set X
  subset : domain ⊆ U
  full : ∀ᵐ x ∂μ, x ∈ domain
  separates : ∀ x ∈ domain, ∀ y ∈ domain, coarse x y → π x = π y → fine x y
  φ : X → ℝ
  ψ : X → ℝ
  expansion : Integrable φ μ
  radius : Integrable ψ μ
  estimate : ∀ x ∈ domain, ∀ y ∈ domain, coarse (T x) (T y) →
    dist (π x) (π y) < Real.exp (-|ψ x|) →
    dist (π (T x)) (π (T y)) ≤ Real.exp (φ x) * dist (π x) (π y)

/-- For each rate above `χ`, choose a transverse coordinate with an
integrable expansion bound and Hölder control on countably many measurable
pieces. Comparisons on a piece use only points of the same coarse class
in the regular set. -/
def LeafCoordinates (μ : Measure X) (T : X ≃ X) (U : Set X)
    (coarse fine : X → X → Prop) (m : ℕ) (χ : ℝ) : Prop :=
  ∀ r > χ, ∃ (G : LeafChart μ T U coarse fine m) (α : ℝ) (K : ℕ → Set X),
    0 < α ∧ α ≤ 1 ∧ (∫ x, G.φ x ∂μ) < α * r ∧
    (∀ k, MeasurableSet (K k)) ∧
    ∀ᵐ x ∂μ, ∃ k, x ∈ K k ∧ ∃ C : ℝ, 0 < C ∧ ∀ y ∈ K k, y ∈ U → coarse y x →
      dist (G.π y) (G.π x) ≤ C * dist y x ^ α

variable {μ : Measure X} {T : X ≃ X} {U : Set X} {coarse fine : X → X → Prop}
    {m : ℕ} {χ : ℝ}

/-- Transfer the geometric estimates to labels on a common invariant
conull set. The fine label must separate every exceptional point from all
other points. No restriction on the coarse label outside the set is needed. -/
theorem LeafCoordinates.holder (H : LeafCoordinates μ T U coarse fine m χ)
    {E : Set X} (hE : MeasurableSet E) (he : ∀ᵐ x ∂μ, x ∈ E) (hsub : E ⊆ U)
    (hi : ∀ x, T x ∈ E ↔ x ∈ E) {L F : Label X}
    (hl : ∀ x ∈ E, ∀ y ∈ E, L.l x = L.l y ↔ coarse x y)
    (hf : ∀ x ∈ E, ∀ y ∈ E, F.l x = F.l y ↔ fine x y)
    (hout : ∀ x y, F.l x = F.l y → x = y ∨ (x ∈ E ∧ y ∈ E)) :
    HolderBound μ T L F m χ := by
  intro r hr
  obtain ⟨G, α, K, hα, hα', hφ, hK, hlocal⟩ := H r hr
  let A : TransverseChart μ T L F m := {
    π := G.π
    measurable := G.measurable
    bounded := G.bounded
    domain := E ∩ G.domain
    full := he.and G.full
    separates := fun x hx y hy h hxy => (hf x hx.1 y hy.1).mpr
      (G.separates x hx.2 y hy.2 ((hl x hx.1 y hy.1).mp h) hxy)
    φ := G.φ
    ψ := G.ψ
    expansion := G.expansion
    radius := G.radius
    estimate := fun x hx y hy h => G.estimate x hx.2 y hy.2
      ((hl (T x) ((hi x).mpr hx.1) (T y) ((hi y).mpr hy.1)).mp h) }
  refine ⟨A, α, fun k => K k ∩ E, hα, hα', hφ, ?_, fun k => (hK k).inter hE, ?_⟩
  · intro x y h
    rcases hout x y h with rfl | ⟨hx, hy⟩
    · rfl
    · exact G.constant x (hsub hx) y (hsub hy) ((hf x hx y hy).mp h)
  · filter_upwards [he, hlocal] with x hx h
    obtain ⟨k, hk, C, hC, hc⟩ := h
    exact ⟨k, ⟨hk, hx⟩, C, hC, fun y hy hxy =>
      hc y hy.1 (hsub hy.2) ((hl y hy.2 x hx).mp hxy)⟩

end LedrappierYoung.Recurrent
