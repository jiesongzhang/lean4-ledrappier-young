import LedrappierYoung.GlobalPartition
import LedrappierYoung.VolumeProfile
import LedrappierYoung.ProfileCut

/-!
# A dimension and an admissible cutoff on each component

The growth curve at threshold s counts each exponent above s with
weight λ - s. Its initial slope determines the dimension, and the
first reciprocal scale on which the slope is exact gives a cutoff.
-/

open MeasureTheory ProbabilityTheory ErgodicTheory Bundle Manifold Set Filter
open InvariantGraphs SmoothDynamics.Frame SmoothDynamics.FastLeaves
open scoped Matrix.Norms.L2Operator ENNReal

namespace LedrappierYoung

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," X ")" => (fun x : X => TangentSpace I(d) x)

noncomputable def gridRate (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹ / 4

theorem gridRate_pos (n : ℕ) : 0 < gridRate n := by unfold gridRate; positivity

variable {d k q : ℕ} {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [ChartedSpace V(d) X] [IsManifold I(d) 1 X] [RiemannianBundle TX(d,X)]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X}
    {a : Choice d X} {U : Set X} {lam : Fin k → ℝ}
    {E : Fin k → X → Submodule ℝ V(d)} {rank : Finset (Fin k) → ℕ}
    {L : ℕ → Label X} {δ : ℕ → ℝ}

/-- The cutoff lies in the last positive gap, even with neutral exponents. -/
theorem RegularSplitting.component_scale (R : RegularSplitting μ T (gen a T) U k lam E rank)
    (H : VolumeFlag μ T U lam (fun z j => tangentBand a z (E j z)) q L δ)
    (ht : Ergodic T μ) (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm) :
    let F := fun s => ∫ y, shiftedStatistic (gen a T) T s y ∂μ
    let b := gridRate (profileCut F)
    IsUnstableDimension d μ T (profileRank F) ∧
      ∀ χ, LeastPositive d μ T χ → 3*b < χ ∧
        ∀ᵐ y ∂μ, leaf T.toEquiv b y = strongLeaf T.toEquiv χ y := by
  intro F b
  obtain ⟨x, hx⟩ := R.full.exists
  let m (j : Fin k) := Module.finrank ℝ (E j x)
  have he (s : ℝ) : F s = ∑ j : Fin k with s < lam j, (lam j - s) * m j :=
    R.integral_shifted ht hf hi hx s
  have h0 : F 0 = ∑ j : Fin k with 0 < lam j, lam j * m j := by
    simpa only [sub_zero] using he 0
  have hm := profileRank_eq lam m h0 (fun n => he ((n : ℝ) + 1)⁻¹)
  by_cases hq : q = 0
  · have hn (j : Fin k) : ¬ 0 < lam j := by rw [H.flag.positive, hq]; simp
    have hno (χ : ℝ) (h : LeastPositive d μ T χ) : False := by
      obtain ⟨y, hy, hχ⟩ := (H.spectrum.full.and h).exists
      obtain ⟨hp, v, hv, hvχ⟩ := hχ.1
      obtain ⟨j, hj⟩ := (H.spectrum.rates y hy).forward v hv
      exact hn j (hp.trans_eq (tendsto_nhds_unique hvχ.2 hj.2))
    refine ⟨⟨?_, fun χ h => (hno χ h).elim⟩, fun χ h => (hno χ h).elim⟩
    simp [hm, hn]
  have hlen := H.flag.length
  let i : Fin k := ⟨q-1, by omega⟩
  have hlast : i.val+1 = q := by dsimp [i]; omega
  have hj := (H.flag.positive i).mpr (by omega)
  have hl := H.least_positive hlast
  have heq (χ : ℝ) (hχ : LeastPositive d μ T χ) : χ = lam i := by
    obtain ⟨_, h, h'⟩ := (hχ.and hl).exists
    exact h.unique h'
  have hm' : 0 < m i := Module.finrank_pos_iff.mpr
    (Submodule.nontrivial_iff_ne_bot.mpr (R.nonzero x hx i))
  have hb : 3*b < lam i := by
    have h := profileCut_le lam m h0 (fun n => he ((n : ℝ) + 1)⁻¹) hj hm'
    dsimp only [b, gridRate]
    linarith
  refine ⟨⟨fun _ => ⟨lam i, hl⟩, ?_⟩, ?_⟩
  · intro χ hχ
    rw [heq χ hχ]
    obtain ⟨K, _, hK⟩ := ((H.levels i hj).2 x hx).1
    have hset : Finset.univ.filter (fun j => 0 < lam j) = Finset.Iic i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, H.flag.positive, Finset.mem_Iic,
        Fin.le_def]
      omega
    rw [hm, hset]
    filter_upwards [hK] with y hy
    rw [hy.2.2.2, R.tangent_rank x hx, R.rank_tangent_sum hx]
    simp only [m, rank_tangentBand]
  · intro χ hχ
    rw [heq χ hχ]
    have hb' : 0 < b := gridRate_pos _
    have hg : InGap lam i b := by
      refine ⟨hb', by linarith, fun j h => ?_⟩
      exact lt_of_le_of_lt (not_lt.mp (fun h' => by
        have := (H.flag.positive j).mp h'
        omega)) hb'
    obtain ⟨_, _, hY, _, _, h⟩ := H.regular
    exact ⟨hb, hY.mono fun y hy => (h i hj y hy).1.gap b hg⟩

end LedrappierYoung
