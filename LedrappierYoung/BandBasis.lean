import LedrappierYoung.SpectralGrowth
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Data.Fintype.BigOperators

/-!
# An adapted basis for a band of exponents

At one regular point, choose bases in the individual Oseledets spaces
and express their union in the fixed Euclidean model of the band.
This pointwise choice is independent of the measurable orthonormal frame
used to define the cocycle.
-/

open MeasureTheory

namespace LedrappierYoung.RegularSplitting

variable {X : Type} [MeasurableSpace X] {μ : Measure X}
    {d k : ℕ} {T : X ≃ᵐ X} {A : X → Matrix (Fin d) (Fin d) ℝ}
    {U : Set X} {lam : Fin k → ℝ} {rank : Finset (Fin k) → ℕ}
    {E : Fin k → X → Submodule ℝ (EuclideanSpace ℝ (Fin d))}

local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "Mdl" I:max => EuclideanSpace ℝ (Fin (rank I))

/-- Each basis vector belongs to the exponent space indexed by its first coordinate. -/
theorem exists_bandBasis (R : RegularSplitting μ T A U k lam E rank)
    (I : Finset (Fin k)) {x : X} (hx : x ∈ U) :
    ∃ b : Module.Basis (Σ i : I, Fin (Module.finrank ℝ (E i.val x))) ℝ (Mdl I),
      ∀ j, R.embed I x (b j) ∈ E j.1.val x := by
  let P : Submodule ℝ V := ⨆ i ∈ I, E i x
  let W (i : I) := (E i.val x).comap P.subtype
  have hW : DirectSum.IsInternal W :=
    DirectSum.isInternal_biSup_submodule_of_iSupIndep (A := fun i => E i x) (I : Set (Fin k))
      ((R.internal x hx).submodule_iSupIndep.comp Subtype.val_injective)
  have hle (i : I) : E i.val x ≤ P :=
    le_iSup₂ (f := fun j (_ : j ∈ I) => E j x) i.val i.property
  let b (i : I) : Module.Basis (Fin (Module.finrank ℝ (E i.val x))) ℝ (W i) :=
    (Module.finBasis ℝ (E i.val x)).map (Submodule.comapSubtypeEquivOfLe (hle i)).symm
  have hr := (R.band I).rank x hx
  let u : Mdl I →ₗ[ℝ] P := (R.embed I x).toLinearMap.codRestrict P ((R.frame I).mem hr)
  let v : P → Mdl I := fun w => coeff ((R.frame I).e x) w.val
  have hl : Function.LeftInverse v u := fun w => coeff_synth ((R.frame I).basis x hr).1 w
  have hr' : Function.RightInverse v u := fun w =>
    Subtype.ext ((R.frame I).reconstruct hr w.property)
  let e : Mdl I ≃ₗ[ℝ] P := LinearEquiv.ofBijective u ⟨hl.injective, hr'.surjective⟩
  have he (w : P) : R.embed I x (e.symm w) = w.val :=
    congrArg Subtype.val (e.apply_symm_apply w)
  refine ⟨(hW.collectedBasis b).map e.symm, fun j => ?_⟩
  rw [Module.Basis.map_apply, he]
  exact hW.collectedBasis_mem b j

/-- Summing over the adapted basis counts each exponent with its multiplicity. -/
theorem sum_bandIndex (I : Finset (Fin k)) (m : Fin k → ℕ) (f : Fin k → ℝ) :
    (∑ j : Σ i : I, Fin (m i.val), f j.1.val) = ∑ i ∈ I, f i * (m i : ℝ) := by
  rw [Fintype.sum_sigma, ← I.sum_coe_sort]
  simp [mul_comm]

end LedrappierYoung.RegularSplitting
