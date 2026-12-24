import LedrappierYoung.WindowChart

/-!
# A pointwise estimate for transverse cell masses

An integrable expansion law supplies the endpoint tracking needed
for the finite-test estimate at slopes above the mean log expansion.
-/

open MeasureTheory Filter InvariantGraphs ErgodicTheory.Entropy
open SmoothDynamics.GrowthTransport SmoothDynamicsErgodic

namespace LedrappierYoung

variable {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ X}
    {L F : Label X} {m : ℕ}

theorem TransverseChart.cell_cost (G : TransverseChart μ T L F m) (ht : Ergodic T μ)
    (P : Block X) (hstep : ∀ x y, L.l (T x) = L.l (T y) ↔ P.read x = P.read y ∧ L.l x = L.l y)
    (hf : ∀ᵐ x ∂μ, HasRate (fun n => (names ht.measurable P n).mass F.l μ x)
      (-condEntropy μ F.alg (symbolPartition μ P.meas).cells))
    {r : ℝ} (hr : 0 < r) (hmean : (∫ x, G.φ x ∂μ) < r)
    (S : ℕ → Block X) (hS : ∀ n x y, (S n).read x = (S n).read y →
      dist (G.π x) (G.π y) ≤ scale (-r) n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop,
      (S n).mass L.l μ x * (names ht.measurable P n).mass F.l μ x ≤
        scale ε n * (names ht.measurable P n).mass L.l μ x :=
  (G.window (fun x y h => ((hstep x y).mp h).2) ht hr hmean).cell_cost ht P hstep hf S hS hε

end LedrappierYoung
