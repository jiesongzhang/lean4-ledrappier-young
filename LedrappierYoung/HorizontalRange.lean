import LedrappierYoung.SpectralCoordinates
import LedrappierYoung.TangentRates

/-!
# The horizontal derivative in the tangent space

The normalizing map may change the coordinates within each block.
Only preservation of the horizontal subspace by its inverse is needed.
The horizontal projection gives injectivity, so inclusion in the desired
tangent sum and equality of dimensions give equality of subspaces.
-/

open MeasureTheory Manifold Bundle SmoothDynamics.Frame

namespace LedrappierYoung.RegularSplitting

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))

variable {d k : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [ChartedSpace V(d) X] [IsManifold I(d) 1 X]
    [RiemannianBundle (fun x : X => TangentSpace I(d) x)]
    {μ : Measure X} {T : X ≃ᵐ X} {U : Set X} {a : Choice d X}
    {lam : Fin k → ℝ} {E : Fin k → X → Submodule ℝ V(d)} {rank : Finset (Fin k) → ℕ}

local notation "Mdl" S:max => EuclideanSpace ℝ (Fin (rank S))

variable (R : RegularSplitting μ T (gen a T) U k lam E rank)
    (I J N : Finset (Fin k))

local notation "Triple" => (Mdl I × Mdl J × Mdl N)

/-- Pull back the horizontal derivative through the normalizing map,
the spectral coordinates and the scaled tangent frame. -/
theorem horizontal_range {x : X} (hx : x ∈ U)
    {G : V(d) →L[ℝ] Triple} (hi : Function.RightInverse G (R.assembly I J N x))
    {e : Triple ≃L[ℝ] Triple} (he : ∀ s : Mdl I, (e.symm (s, 0)).2 = 0)
    {c : ℝ} (hc : c ≠ 0) (L : Mdl I →L[ℝ] TangentSpace I(d) x)
    (hL : ∀ s, e (G (c • a.e x (L s))) = (s, 0)) :
    LinearMap.range L.toLinearMap = ⨆ j ∈ I, tangentBand a x (E j x) := by
  have hinj : Function.Injective L.toLinearMap := by
    intro s t h
    change L s = L t at h
    have hs := hL s
    rw [h, hL t] at hs
    exact (congrArg Prod.fst hs).symm
  letI : FiniteDimensional ℝ (TangentSpace I(d) x) :=
    .of_injective (a.e x).toLinearEquiv.toLinearMap (a.e x).injective
  apply Submodule.eq_of_le_of_finrank_eq
  · have hsum : tangentBand a x (⨆ j ∈ I, E j x) = ⨆ j ∈ I, tangentBand a x (E j x) := by
      simp only [tangentBand_iSup]
    rw [← hsum]
    rintro _ ⟨s, rfl⟩
    apply (mem_tangentBand a x _ (L s)).mpr
    have hcoord : G (c • a.e x (L s)) = e.symm (s, 0) := by
      rw [← hL s, e.symm_apply_apply]
    have hv : c • a.e x (L s) ∈ ⨆ j ∈ I, E j x := by
      rw [← hi (c • a.e x (L s)), hcoord, assembly, bandSum_apply, he s]
      change R.embed I x (e.symm (s, 0)).1 + (R.embed J x 0 + R.embed N x 0) ∈ _
      rw [map_zero, map_zero, add_zero, add_zero]
      exact (R.frame I).mem ((R.band I).rank x hx) _
    have hw := (⨆ j ∈ I, E j x : Submodule ℝ V(d)).smul_mem c⁻¹ hv
    rwa [inv_smul_smul₀ hc] at hw
  · rw [LinearMap.finrank_range_of_inj hinj, R.tangent_rank x hx I]
    exact finrank_euclideanSpace_fin

end LedrappierYoung.RegularSplitting
