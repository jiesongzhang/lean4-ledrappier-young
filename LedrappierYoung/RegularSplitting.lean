import LedrappierYoung.InvariantBand
import LedrappierYoung.AngleControl
import LedrappierYoung.MeasurableBasis
import LedrappierYoung.BandRates

/-!
# Simultaneous regularity of all Oseledets bands

The direct sum, the ranks and growth rates of every partial sum, and
the bounds for the complementary projections hold on one invariant
conull set. The choice of this set is independent of the angle tolerance.
-/

open MeasureTheory Filter ErgodicTheory
open scoped Topology Matrix.Norms.L2Operator

namespace LedrappierYoung

variable {X : Type} [MeasurableSpace X] {d : ℕ} {μ : Measure X} {T : X ≃ᵐ X}

local notation "V" => EuclideanSpace ℝ (Fin d)

/-- An Oseledets splitting with fixed Euclidean models for all sums of
exponent spaces, including the empty sum. -/
structure RegularSplitting (μ : Measure X) (T : X ≃ᵐ X) (A : X → Matrix (Fin d) (Fin d) ℝ)
    (U : Set X) (k : ℕ) (lam : Fin k → ℝ) (E : Fin k → X → Submodule ℝ V)
    (rank : Finset (Fin k) → ℕ) : Prop where
  set : MeasurableSet U
  full : ∀ᵐ x ∂μ, x ∈ U
  inv : ∀ x, T x ∈ U ↔ x ∈ U
  strict : StrictAnti lam
  meas : ∀ i, MeasurableSubspace (E i)
  internal : ∀ x ∈ U, DirectSum.IsInternal (fun i => E i x)
  nonzero : ∀ x ∈ U, ∀ i, E i x ≠ ⊥
  band : ∀ I, InvariantBand T A U (fun x => ⨆ i ∈ I, E i x) (rank I)
  frames : ∀ I, Nonempty (FiberFrame (fun x => ⨆ i ∈ I, E i x) (rank I))
  rates : ∀ x ∈ U, ∀ I : Finset (Fin k), ∀ v ∈ (⨆ i ∈ I, E i x), v ≠ 0 →
    ∃ i ∈ I, ∃ j ∈ I,
      Tendsto (fun n : ℕ => Real.log ‖backwardOrbitCLM A T x n v‖ / (n : ℝ))
        atTop (𝓝 (-lam i)) ∧
      Tendsto (fun n : ℕ => Real.log ‖backwardOrbitCLM A T x (-(n : ℤ)) v‖ / (n : ℝ))
        atTop (𝓝 (lam j))
  angles : ∀ θ > 0, ∃ C : X → ℝ, Measurable C ∧ (∀ x, 1 ≤ C x) ∧
    ∀ x ∈ U, ∀ n : ℕ, ∀ I : Finset (Fin k),
      ∀ v ∈ (⨆ i ∈ I, E i (T.symm^[n] x)), ∀ w ∈ (⨆ i ∈ Iᶜ, E i (T.symm^[n] x)),
        ‖v‖ ≤ C x * scale θ n * ‖v + w‖

/-- The two-sided multiplicative ergodic theorem supplies a regular
splitting under the logarithmic integrability assumptions alone. -/
theorem regular_splitting [IsProbabilityMeasure μ] (ht : Ergodic T μ)
    (A : X → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ x, (A x).det ≠ 0) (hmeas : Measurable A)
    (hint : IntegrableLogNorm A μ) (hint' : IntegrableLogNorm (fun x => (A x)⁻¹) μ) :
    ∃ k lam E rank U, RegularSplitting μ T A U k lam E rank := by
  obtain ⟨k, lam, E, hanti, hm, hreg⟩ := oseledets_band_rates ht A hA hmeas hint hint'
  obtain ⟨G, _, hg, _, hangle⟩ := angle_control ht A hA hint hint' E hm
    (hreg.mono fun _ hx => ⟨hx.1, hx.2.2.1⟩)
  have he (I : Finset (Fin k)) : ∀ᵐ x ∂μ,
      Submodule.map (Matrix.toEuclideanCLM (𝕜 := ℝ) (A x)).toLinearMap
        (⨆ i ∈ I, E i x) = ⨆ i ∈ I, E i (T x) := by
    filter_upwards [hreg] with x hx
    simp only [Submodule.map_iSup, hx.2.2.1]
  choose rank hrank using fun I => rank_constant ht hA (MeasurableSubspace.biSup hm I) (he I)
  have hall := hreg.and ((ae_all_iff.mpr hrank).and ((ae_all_iff.mpr he).and hg))
  obtain ⟨D, hD, hd, hgood⟩ := exists_measurable_conull_of_ae _ hall
  have hpres := ht.toMeasurePreserving
  obtain ⟨U, hU, hu, hsub, hi⟩ := invariant_core (T := T.toEquiv)
    hpres (hpres.symm T) hD (ae_iff.mpr hd)
  have good := fun x hx => hgood x (hsub hx)
  refine ⟨k, lam, E, rank, U, hU, hu, hi, hanti, hm,
    fun x hx => (good x hx).1.1, fun x hx => (good x hx).1.2.1, ?_, ?_,
    fun x hx => (good x hx).1.2.2.2, ?_⟩
  · exact fun I => ⟨hmeas, hA, hU, hi, fun x hx => (good x hx).2.1 I,
      fun x hx => (good x hx).2.2.1 I⟩
  · intro I
    obtain ⟨e, hem, heb⟩ := measurable_onb (MeasurableSubspace.biSup hm I) (rank I)
    exact ⟨⟨e, hem, heb⟩⟩
  · intro θ hθ
    obtain ⟨C, hC, hc, hbound⟩ := hangle θ hθ
    exact ⟨C, hC, hc, fun x hx => hbound x (good x hx).2.2.2⟩

end LedrappierYoung
