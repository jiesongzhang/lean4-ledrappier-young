import LedrappierYoung.RegularSplitting
import LedrappierYoung.BandCocycle

/-!
# Block growth from the Oseledets splitting

A band of forward exponents in [-c-σ,-c+σ] has backward centre c
and width σ. The same choice of Euclidean model works for every
admissible interval.
-/

open MeasureTheory Set Filter ErgodicTheory
open scoped Topology Matrix.Norms.L2Operator

namespace LedrappierYoung.RegularSplitting

variable {X : Type} [MeasurableSpace X] {μ : Measure X}
    {d k : ℕ} {T : X ≃ᵐ X} {A : X → Matrix (Fin d) (Fin d) ℝ}
    {U : Set X} {lam : Fin k → ℝ} {rank : Finset (Fin k) → ℕ}
    {E : Fin k → X → Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    {K c σ : ℝ}

local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "mat" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)
local notation "Mdl" I:max => EuclideanSpace ℝ (Fin (rank I))

variable (R : RegularSplitting μ T A U k lam E rank)


noncomputable def frame (I : Finset (Fin k)) :
    FiberFrame (fun x => ⨆ i ∈ I, E i x) (rank I) :=
  Classical.choice (R.frames I)

noncomputable def step (I : Finset (Fin k)) (x : X) : Mdl I ≃L[ℝ] Mdl I :=
  (R.frame I).step (R.band I) x

noncomputable def embed (I : Finset (Fin k)) (x : X) : Mdl I →L[ℝ] V :=
  synth ((R.frame I).e x)

theorem intertwine (I : Finset (Fin k)) {x : X} (hx : x ∈ U) (v : Mdl I) :
    R.embed I (T.symm x) (R.step I x v) = mat (backwardGen A T x) (R.embed I x v) := by
  unfold step embed
  rw [FiberFrame.step_eq _ _ hx, FiberFrame.back_eq _ (R.band I) hx]

theorem symm_measurable (I : Finset (Fin k)) :
    Measurable fun p : X × Mdl I => (R.step I p.1).symm p.2 :=
  (R.frame I).symm_measurable (R.band I)

/-- Each of the two extremal exponents comes from a nonzero ambient vector. -/
noncomputable def growth (I : Finset (Fin k)) (hk : 1 ≤ K)
    (hK : ∀ x ∈ U, ‖A x‖ ≤ K ∧ ‖(A x)⁻¹‖ ≤ K)
    (hs : 0 ≤ σ) (hr : ∀ i ∈ I, -lam i ≤ c + σ ∧ lam i ≤ -c + σ) :
    BlockGrowth T.toEquiv U (R.step I) c σ K := by
  let F := R.frame I
  have G := R.band I
  refine ⟨F.iter T A, hs, hk, fun x hx => F.step_bound G hx (hK _ (G.past hx)).2 hk,
    fun x hx => F.symm_bound G hx (hK _ (G.past hx)).1 hk, ?_, fun _ hx => F.iter_zero G hx,
    fun _ hx => F.iter_shift G hx, ?_⟩
  · intro j v
    exact ((F.iter_measurable G j).comp (measurable_id.prodMk (measurable_const (a := v)))).norm
  intro x hx v hv
  have h₁ := G.rank _ hx
  have h₂ : synth (F.e x) v ≠ 0 := by
    rw [← norm_pos_iff, norm_synth (F.basis x h₁).1]
    exact norm_pos_iff.mpr hv
  obtain ⟨i, hi, j, hj, hf, hb⟩ := R.rates x hx I _ (F.mem h₁ v) h₂
  refine ⟨-lam i, lam j, (hr i hi).1, (hr j hj).2, ?_, ?_⟩
  · simp_rw [F.norm_iter G hx]
    exact hf
  · simp_rw [F.norm_iter G hx]
    exact hb

end LedrappierYoung.RegularSplitting
