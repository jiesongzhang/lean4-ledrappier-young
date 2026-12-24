import LedrappierYoung.SpectralGrowth
import LedrappierYoung.BandAddition
import LedrappierYoung.MeasurableInverse

/-!
# Measurable block diagonalization with subexponential distortion

The forward coordinate map adds the vectors in the three bands. Its
inverse uses oblique projections. We only need the inverse on the
common invariant set where all ranks are constant.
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

variable (I J N : Finset (Fin k))
local notation "Triple" => (Mdl I × Mdl J × Mdl N)

noncomputable def assembly (x : X) : Triple →L[ℝ] V :=
  bandSum (R.embed I x) (R.embed J x) (R.embed N x)

theorem assembly_measurable : Measurable fun p : X × Triple => R.assembly I J N p.1 p.2 := by
  have ha := (R.frame I).synthesis.comp
    ((measurable_fst : Measurable (Prod.fst : X × Triple → X)).prodMk measurable_snd.fst)
  have hb := (R.frame J).synthesis.comp
    ((measurable_fst : Measurable (Prod.fst : X × Triple → X)).prodMk measurable_snd.snd.fst)
  have hc := (R.frame N).synthesis.comp
    ((measurable_fst : Measurable (Prod.fst : X × Triple → X)).prodMk measurable_snd.snd.snd)
  exact ha.add (hb.add hc)

theorem assembly_eq {x : X} (hx : x ∈ U) (p : Triple) :
    mat (backwardGen A T x) (R.assembly I J N x p) =
      R.assembly I J N (T.symm x) (R.step I x p.1, R.step J x p.2.1, R.step N x p.2.2) := by
  simp only [assembly, bandSum_apply, map_add, R.intertwine _ hx]

variable (hIJ : Disjoint I J) (hIN : Disjoint I N) (hJN : Disjoint J N)
    (hu : I ∪ J ∪ N = Finset.univ)
include hIJ hIN hJN hu

private theorem assembly_estimates (θ : ℝ) (hθ : 0 < θ) :
    ∃ C : X → ℝ, Measurable C ∧ (∀ x, 1 ≤ C x) ∧
      ∀ x ∈ U, ∀ n : ℕ, let y := T.symm^[n] x
        Function.Bijective (R.assembly I J N y) ∧
        ∀ p, ‖R.assembly I J N y p‖ ≤ 3 * ‖p‖ ∧
          ‖p‖ ≤ C x * scale θ n * ‖R.assembly I J N y p‖ := by
  obtain ⟨C, hC, hc, ha⟩ := R.angles θ hθ
  refine ⟨C, hC, hc, ?_⟩
  intro x hx n y
  have hp : MapsTo T.symm U U := fun _ h => (R.band I).past h
  have hy : y ∈ U := hp.iterate n hx
  have hr (L) := (R.band L).rank y hy
  exact bandSum_estimates (fun i => E i y) (R.internal _ hy) I J N hIJ hIN hJN hu
    (ha x hx n) (R.embed I y) (R.embed J y) (R.embed N y)
    (norm_synth ((R.frame I).basis _ (hr I)).1)
    (norm_synth ((R.frame J).basis _ (hr J)).1)
    (norm_synth ((R.frame N).basis _ (hr N)).1)
    ((R.frame I).range_eq (hr I)) ((R.frame J).range_eq (hr J)) ((R.frame N).range_eq (hr N))

theorem coordinates :
    ∃ G : X → V →L[ℝ] Triple, (Measurable fun p : X × V => G p.1 p.2) ∧
      (∀ x ∈ U, Function.LeftInverse (G x) (R.assembly I J N x) ∧
        Function.RightInverse (G x) (R.assembly I J N x)) ∧
      (∀ x ∈ U, ‖R.assembly I J N x‖ ≤ 3) ∧
      (∀ θ > 0, ∃ C : X → ℝ, Measurable C ∧ (∀ x, 1 ≤ C x) ∧
        ∀ x ∈ U, ∀ n : ℕ, ‖G (T.symm^[n] x)‖ ≤ C x * scale θ n) ∧
      ∀ x ∈ U, ∀ p, G (T.symm x) (mat (backwardGen A T x) (R.assembly I J N x p)) =
        (R.step I x p.1, R.step J x p.2.1, R.step N x p.2.2) := by
  have est := R.assembly_estimates I J N hIJ hIN hJN hu
  obtain ⟨_, _, _, h⟩ := est 1 zero_lt_one
  obtain ⟨G, hm, hi⟩ := measurable_inverse (F := R.assembly I J N) R.set
    (R.assembly_measurable I J N) (fun x hx => (h x hx 0).1)
  refine ⟨G, hm, hi, ?_, ?_, ?_⟩
  · exact fun x hx => ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
      fun p => ((h x hx 0).2 p).1
  · intro θ hθ
    obtain ⟨C, hC, hc, ha⟩ := est θ hθ
    refine ⟨C, hC, hc, ?_⟩
    intro x hx n
    have hp : MapsTo T.symm U U := fun _ h => (R.band I).past h
    have hy := hp.iterate n hx
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (zero_le_one.trans (hc x)) (scale_pos _ _).le) fun v => ?_
    have hv := ((ha x hx n).2 (G (T.symm^[n] x) v)).2
    rw [(hi _ hy).2 v] at hv
    exact hv
  intro x hx p
  rw [R.assembly_eq I J N hx, (hi _ ((R.band I).past hx)).1 _]

end LedrappierYoung.RegularSplitting
