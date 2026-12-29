import LedrappierYoung.SpectrumUnique

/-!
# Pointwise sums of positive Lyapunov exponents

The forward and backward tangent rates at a single point determine
the exponents and their multiplicities. This definition allows the
number of exponents and the multiplicities to vary with the point.
-/

open MeasureTheory Bundle Manifold Filter

namespace LedrappierYoung

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," X ")" => (fun x : X => TangentSpace I(d) x)

/-- The sum of the positive exponents, counted with the dimensions
of the tangent subspaces characterized by the two-sided rate tests. -/
def HasPositiveLyapunovSum (d : ℕ) {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [ChartedSpace V(d) X] [RiemannianBundle TX(d,X)] (T : X ≃ᵐ X) (x : X) (s : ℝ) : Prop :=
  ∃ (k : ℕ) (lam : Fin k → ℝ) (W : Fin k → Submodule ℝ (TangentSpace I(d) x)),
    StrictAnti lam ∧ TangentRates d T x lam W ∧
      s = ∑ i : Fin k with 0 < lam i, lam i * Module.finrank ℝ (W i)

variable {d k k' : ℕ} {X : Type}

section Pointwise

variable [TopologicalSpace X] [MeasurableSpace X] [ChartedSpace V(d) X]
    [RiemannianBundle TX(d,X)] {T : X ≃ᵐ X} {x : X} {s t : ℝ}
    {lam : Fin k → ℝ} {lam' : Fin k' → ℝ}
    {W : Fin k → Submodule ℝ (TangentSpace I(d) x)}
    {W' : Fin k' → Submodule ℝ (TangentSpace I(d) x)}

private theorem match_tangent_rate (R : TangentRates d T x lam W)
    (R' : TangentRates d T x lam' W') (i : Fin k) : ∃ j, lam i = lam' j := by
  obtain ⟨v, hv, hr, _⟩ := R.realized i
  obtain ⟨j, hr'⟩ := R'.forward v hv
  exact ⟨j, tendsto_nhds_unique hr.2 hr'.2⟩

/-- Two lists of distinct tangent rates at the same point determine
the same exponent spaces after reindexing. -/
theorem TangentRates.reindex (R : TangentRates d T x lam W) (R' : TangentRates d T x lam' W')
    (h : Function.Injective lam) (h' : Function.Injective lam') :
    ∃ e : Fin k ≃ Fin k', ∀ i, lam i = lam' (e i) ∧ W i = W' (e i) := by
  choose f hf using match_tangent_rate R R'
  have hinj : Function.Injective f := by
    intro i j hij
    apply h
    rw [hf i, hf j, hij]
  have hsurj : Function.Surjective f := by
    intro j
    obtain ⟨i, hi⟩ := match_tangent_rate R' R j
    exact ⟨i, h' ((hf i).symm.trans hi.symm)⟩
  refine ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun i => ⟨hf i, ?_⟩⟩
  change W i = W' (f i)
  ext v
  rw [R.test i v, R'.test (f i) v, hf i]

theorem HasPositiveLyapunovSum.unique (hs : HasPositiveLyapunovSum d T x s)
    (ht : HasPositiveLyapunovSum d T x t) : s = t := by
  obtain ⟨k, a, D, ha, R, rfl⟩ := hs
  obtain ⟨k', a', D', ha', R', rfl⟩ := ht
  obtain ⟨e, he⟩ := R.reindex R' ha.injective ha'.injective
  apply Finset.sum_equiv e
  · intro i
    simp only [Finset.mem_filter, Finset.mem_univ, (he i).1]
  · intro i _
    rw [(he i).1, (he i).2]

theorem HasPositiveLyapunovSum.nonneg (hs : HasPositiveLyapunovSum d T x s) : 0 ≤ s := by
  obtain ⟨k, a, D, _, _, rfl⟩ := hs
  exact Finset.sum_nonneg fun _ hi =>
    mul_nonneg (Finset.mem_filter.mp hi).2.le (Nat.cast_nonneg _)

end Pointwise

variable [MetricSpace X] [MeasurableSpace X] [ChartedSpace V(d) X]
    [RiemannianBundle TX(d,X)] {μ : Measure X} {T : X ≃ᵐ X} {x : X}
    {U : Set X} {lam : Fin k → ℝ} {W : ∀ y : X, Fin k → Submodule ℝ (TangentSpace I(d) y)}

theorem TangentSpectrum.hasPositiveLyapunovSum (S : TangentSpectrum μ T U lam W) (hx : x ∈ U) :
    HasPositiveLyapunovSum d T x
      (∑ i : Fin k with 0 < lam i, lam i * Module.finrank ℝ (W x i)) :=
  ⟨k, lam, W x, S.decreasing, S.rates x hx, rfl⟩

/-- The sum at any regular point represents the pointwise sum almost everywhere. -/
theorem TangentSpectrum.ae_hasPositiveLyapunovSum (S : TangentSpectrum μ T U lam W)
    (hx : x ∈ U) :
    ∀ᵐ y ∂μ, HasPositiveLyapunovSum d T y
      (∑ i : Fin k with 0 < lam i, lam i * Module.finrank ℝ (W x i)) := by
  filter_upwards [S.full] with y hy
  refine ⟨k, lam, W y, S.decreasing, S.rates y hy, ?_⟩
  exact Finset.sum_congr rfl fun i _ => by rw [S.rank_eq hx hy i]

end LedrappierYoung
