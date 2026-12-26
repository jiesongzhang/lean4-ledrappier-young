import LedrappierYoung.DiskTracking
import LedrappierYoung.SpectralCoordinates
import LedrappierYoung.SpectralIntervals
import LedrappierYoung.BoundedSplitting
import LedrappierYoung.DiagonalCost
import LedrappierYoung.MetricTracking
import LedrappierYoung.AmbientDerivative
import LedrappierYoung.LocalLyapunov

/-!
# Fast disks and transverse coordinates from the ambient derivative

Choose one nonnegative exponent. All faster directions form the disk
domain and the selected exponent space supplies transverse coordinates.
No invariant splitting is needed in the original charts.
-/

open Metric SmoothDynamics.FastLeaves

open MeasureTheory Set Filter ErgodicTheory
open scoped Topology Matrix.Norms.L2Operator

namespace LedrappierYoung.RegularSplitting

variable {X : Type} [MeasurableSpace X] [MetricSpace X] {μ : Measure X}
    {d k : ℕ} {T : X ≃ᵐ X} {A : X → Matrix (Fin d) (Fin d) ℝ}
    {U : Set X} {lam : Fin k → ℝ} {rank : Finset (Fin k) → ℕ}
    {E : Fin k → X → Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    {K c σ : ℝ}

local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "mat" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)

variable (R : RegularSplitting μ T A U k lam E rank)

variable {D : X → Set X} {p : X → X → EuclideanSpace ℝ (Fin d)}
    {f : X → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {B M α τ a a' t ζ u : ℝ}

/-- A disk in the faster directions and a transverse coordinate in the
selected direction, with a common tracking radius in the base metric. -/
def LocalEstimates (μ : Measure X) (T : X ≃ᵐ X) (U : Set X)
    (rank : Finset (Fin k) → ℕ) (i : Fin k) (B u τ a a' t ζ : ℝ) : Prop :=
    ∃ (Y : Set X) (ρ C : X → ℝ), Y ⊆ U ∧ MeasurableSet Y ∧ (∀ᵐ x ∂μ, x ∈ Y) ∧
      (∀ x, T x ∈ Y ↔ x ∈ Y) ∧ Measurable ρ ∧ (∀ x, 0 < ρ x) ∧ (∀ x, ρ x ≤ u) ∧
      (∀ x, |Real.log (ρ (T x)) - Real.log (ρ x)| ≤ ζ) ∧ Measurable C ∧
      (∀ x ∈ Y, ∃ j : EuclideanSpace ℝ (Fin (rank (Finset.Iio i))) → X, j 0 = x ∧
        (∀ s, ‖s‖ ≤ 1 → ∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] (j s)) ≤
          3 * B * scale (-t) n) ∧
        (∀ s, ‖s‖ ≤ 1 → ∀ v, ‖v‖ ≤ 1 → dist s v ≤ C x * dist (j s) (j v) ∧
          dist (j s) (j v) ≤ 3 * B * dist s v) ∧
        (Continuous T.symm → ∃ w : ℝ, 0 < w ∧ w ≤ 1 ∧ ∀ s, ‖s‖ ≤ w →
          Recurrent.Tracks T.toEquiv ρ x (j s) ∧ ∀ q < t, j s ∈ leaf T.toEquiv q x)) ∧
      ∀ (Z : Set X) (z : X → X) (pairs : X → X → Prop), MeasurableSet Z →
        Measurable z → MapsTo z Z Y → (∀ x ∈ Z, Recurrent.Tracks T.toEquiv ρ (z x) x) →
        (∀ x ∈ Z, ∀ y ∈ Z, pairs x y → z x = z y) →
        (∀ x ∈ Z, ∀ y ∈ Z, pairs x y → y ∈ leaf T.toEquiv τ x) →
        ∃ (π : X → EuclideanSpace ℝ (Fin (rank {i}))) (L : X → ℝ), Measurable π ∧
          (∀ x, ‖π x‖ ≤ 1) ∧ Measurable L ∧ (∀ x, 1 ≤ L x) ∧
          ∀ x ∈ Z, ∀ y ∈ Z, pairs x y →
            BackwardControl T.toEquiv x y (dist (π x) (π y)) a a' t (L x)

local notation "Mdl" I:max => EuclideanSpace ℝ (Fin (rank I))

/-- Group the faster, selected and slower spaces in one change of coordinates.
The resulting three growth bounds and raw charts serve both the disk
construction and the terminal contraction estimate. -/
theorem split_charts
    (hk : 1 ≤ K) (hK : ∀ x ∈ U, ‖A x‖ ≤ K ∧ ‖(A x)⁻¹‖ ≤ K)
    (P : AmbientCharts T.toEquiv U D p f B)
    (F : AmbientDerivative U f (fun x => mat (backwardGen A T x)) M α)
    (i : Fin k) (hfast : ∀ j < i, t < lam j) (hslow : ∀ j > i, lam j < τ) :
    let I := Finset.Iio i
    let J : Finset (Fin k) := {i}
    let N := Finset.Ioi i
    ∃ (c σ l b ξ ν : ℝ) (G : X → V →L[ℝ] (Mdl I × Mdl J × Mdl N)),
      Nonempty (BlockGrowth T.toEquiv U (R.step I) c σ K) ∧
      Nonempty (BlockGrowth T.toEquiv U (R.step J) (-lam i) 0 K) ∧
      Nonempty (BlockGrowth T.toEquiv U (R.step N) b ξ K) ∧
      c + σ < -l ∧ t < l ∧ -ν < b - ξ ∧ ν < τ ∧
      (∀ θ > 0, ∃ C, RawCharts T.toEquiv U D (fun x y => G x (p x y))
        (fun x v => G (T.symm x) (f x (R.assembly I J N x v)))
        (R.step J) (R.step N) C (3 * B) θ) ∧
      VariableDerivative T.toEquiv U
        (fun x v => G (T.symm x) (f x (R.assembly I J N x v)))
        (R.step I) (R.step J) (R.step N) (fun x => max 1 ‖G x‖) (3 * M * (3 : ℝ) ^ α) α := by
  intro I J N
  have hIJ : Disjoint I J := by simp [I, J]
  have hIN : Disjoint I N := Finset.disjoint_left.mpr fun _ h₁ h₂ =>
    lt_asymm (Finset.mem_Iio.mp h₁) (Finset.mem_Ioi.mp h₂)
  have hJN : Disjoint J N := by simp [J, N]
  have ht₀ : I ∪ J ∪ N = Finset.univ := by
    ext j
    simp only [I, J, N, Finset.mem_union, Finset.mem_singleton, Finset.mem_Iio,
      Finset.mem_Ioi, Finset.mem_univ, iff_true]
    exact (or_assoc).mpr (lt_trichotomy j i)
  obtain ⟨G, hm, hi, hL, hang, hd⟩ := R.coordinates I J N hIJ hIN hJN ht₀
  obtain ⟨c, σ, l, hs₁, hr₁, hf, hl⟩ := faster_interval hfast
  obtain ⟨b, ξ, ν, hs₂, hr₂, hsl, hν⟩ := slower_interval hslow
  have GS := R.growth I hk hK hs₁ hr₁
  have GW := R.growth (c := -lam i) (σ := 0) J hk hK le_rfl (by simp [J])
  have GV := R.growth N hk hK hs₂ hr₂
  have hc := P.transfer (R.assembly_measurable I J N) hm hi R.inv hL hang
    (R.symm_measurable J) (R.symm_measurable N)
  let Q (x : X) := mat (A (T.symm x))
  let B₀ (x : X) := mat (backwardGen A T x)
  have hQ (x : X) (_ : x ∈ U) :
      Function.LeftInverse (Q x) (B₀ x) ∧ Function.RightInverse (Q x) (B₀ x) :=
    ⟨matrix_right ((R.band J).det _), matrix_left ((R.band J).det _)⟩
  have hm₀ (x : X) (hx : x ∈ U) : ‖B₀ x‖ ≤ K ∧ ‖Q x‖ ≤ K := by
    simp only [B₀, backwardGen, Q, Matrix.l2_opNorm_toEuclideanCLM]
    exact (hK _ ((R.band J).past hx)).symm
  have hcost := diagonal_cost hm hi R.inv hQ hm₀ hd GS GW GV
  exact ⟨c, σ, l, b, ξ, ν, G, ⟨GS⟩, ⟨GW⟩, ⟨GV⟩, hf, hl, hsl, hν, hc,
    F.transfer hcost hL hd⟩

include R in
/-- Metric tracking at a positive or zero exponent. At zero, take a negative
cutoff below the lower tolerance. The disk still follows the faster directions. -/
theorem local_estimates_nonneg [IsProbabilityMeasure μ] (ht : Ergodic T μ)
    (hk : 1 ≤ K) (hK : ∀ x ∈ U, ‖A x‖ ≤ K ∧ ‖(A x)⁻¹‖ ≤ K)
    (P : AmbientCharts T.toEquiv U D p f B)
    (F : AmbientDerivative U f (fun x => mat (backwardGen A T x)) M α)
    (hu : 0 < u) (hs : u ≤ 1) (hball : ∀ x ∈ U, closedBall x u ⊆ D x)
    (i : Fin k) (hχ : 0 ≤ lam i)
    (hfast : ∀ j < i, t < lam j) (hslow : ∀ j > i, lam j < τ)
    (ha : τ < a) (ha' : a < lam i) (hb : lam i < a') (hb' : a' < t) (hζ : 0 < ζ) :
    LocalEstimates μ T U rank i B u τ a a' t ζ := by
  obtain ⟨c, σ, l, b, ξ, ν, G, ⟨GS⟩, ⟨GW⟩, ⟨GV⟩, hf, hl, hsl, hν, hc, hder⟩ :=
    R.split_charts hk hK P F i hfast hslow
  let w := min ζ (t / 2)
  have htpos := hχ.trans_lt (hb.trans hb')
  have hw : 0 < w := lt_min hζ (half_pos htpos)
  obtain ⟨Y, r, C, hY, h₁, h₂, h₃, hr, hp, hsmall, hbound, hj, hC, hjets, hcoord⟩ :=
    RawCharts.local_estimates_variable_nonneg hc hder ht.toMeasurePreserving
      (ht.toMeasurePreserving.symm T) R.set R.full R.inv GS GW GV hf hsl hν ha ha' hχ hb hb' hl
      (show 0 < w / 3 by positivity)
  obtain ⟨hmρ, hpρ, huρ, hjρ⟩ := metricRadius_bounds P.size hu hr hp hsmall hj
  refine ⟨Y, metricRadius u B r, C, hY, h₁, h₂, h₃, hmρ, hpρ, huρ,
    fun x => (hjρ x).trans (min_le_left _ _), hC, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, hj₀, hdist, hbi⟩ := hjets x hx
    refine ⟨j, hj₀, hdist, hbi, fun hcont => ?_⟩
    have hwt : w < t := (min_le_right _ _).trans_lt (half_lt_self htpos)
    have hB := zero_lt_one.trans_le P.size
    refine disk_tracks (T := T.toEquiv) hcont hpρ hjρ hwt (by positivity) hdist ?_
    intro s h
    simpa only [hj₀, dist_zero_right] using (hbi s h 0 (by simp)).2
  intro Z z pairs hZ hz hmap htrack
  exact hcoord Z z pairs hZ hz hmap (fun x hx => P.follows_of_tracks hball hs hY h₃ hp
    hbound huρ (hmap hx) (htrack x hx))

include R in
/-- The test for a common reference uses only the original distance.
Both the full set and the radius may depend on the rates and tolerance. -/
theorem local_estimates [IsProbabilityMeasure μ] (ht : Ergodic T μ)
    (hk : 1 ≤ K) (hK : ∀ x ∈ U, ‖A x‖ ≤ K ∧ ‖(A x)⁻¹‖ ≤ K)
    (P : AmbientCharts T.toEquiv U D p f B)
    (F : AmbientDerivative U f (fun x => mat (backwardGen A T x)) M α)
    (hu : 0 < u) (hs : u ≤ 1) (hball : ∀ x ∈ U, closedBall x u ⊆ D x)
    (i : Fin k) (hχ : 0 < lam i)
    (hfast : ∀ j < i, t < lam j) (hslow : ∀ j > i, lam j < τ)
    (ha : τ < a) (ha' : a < lam i) (hb : lam i < a') (hb' : a' < t) (hζ : 0 < ζ) :
    LocalEstimates μ T U rank i B u τ a a' t ζ :=
  R.local_estimates_nonneg ht hk hK P F hu hs hball i hχ.le hfast hslow ha ha' hb hb' hζ

end LedrappierYoung.RegularSplitting
