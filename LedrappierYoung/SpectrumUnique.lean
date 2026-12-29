import LedrappierYoung.RiemannianFormula

/-!
# Uniqueness of the positive Lyapunov sum

At a common regular point the forward rates identify the exponents,
and the two-sided tests identify their tangent spaces. Constant ranks
then allow the two sums to be evaluated at different regular points.
-/

open MeasureTheory Bundle Manifold Filter

namespace LedrappierYoung.TangentSpectrum

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))

variable {d k k' : ℕ} {X : Type} [MetricSpace X] [MeasurableSpace X]
    [ChartedSpace V(d) X] [RiemannianBundle (fun x : X => TangentSpace I(d) x)]
    {μ : Measure X} {T : X ≃ᵐ X} {U U' : Set X} {x x' z : X}
    {lam : Fin k → ℝ} {lam' : Fin k' → ℝ}
    {W : ∀ x : X, Fin k → Submodule ℝ (TangentSpace I(d) x)}
    {W' : ∀ x : X, Fin k' → Submodule ℝ (TangentSpace I(d) x)}

theorem rank_eq (S : TangentSpectrum μ T U lam W) (hx : x ∈ U) (hz : z ∈ U) (i : Fin k) :
    Module.finrank ℝ (W x i) = Module.finrank ℝ (W z i) := by
  have e (y : X) : (⨆ j ∈ ({i} : Finset (Fin k)), W y j) = W y i := by
    rw [← Finset.sup_eq_iSup, Finset.sup_singleton]
  have h := S.ranks x hx z hz {i}
  rw [e x, e z] at h
  exact h

private theorem match_rate (S : TangentSpectrum μ T U lam W)
    (S' : TangentSpectrum μ T U' lam' W') (hz : z ∈ U) (hz' : z ∈ U') (i : Fin k) :
    ∃ j, lam i = lam' j := by
  obtain ⟨v, hv, hr, _⟩ := (S.rates z hz).realized i
  obtain ⟨j, hr'⟩ := (S'.rates z hz').forward v hv
  exact ⟨j, tendsto_nhds_unique hr.2 hr'.2⟩

/-- A common regular point determines a bijection preserving both
the exponents and their pure tangent spaces. -/
theorem reindex_at (S : TangentSpectrum μ T U lam W) (S' : TangentSpectrum μ T U' lam' W')
    (hz : z ∈ U) (hz' : z ∈ U') :
    ∃ e : Fin k ≃ Fin k', ∀ i, lam i = lam' (e i) ∧ W z i = W' z (e i) := by
  choose f hf using match_rate S S' hz hz'
  have hinj : Function.Injective f := by
    intro i j h
    apply S.decreasing.injective
    rw [hf i, hf j, h]
  have hsurj : Function.Surjective f := by
    intro j
    obtain ⟨i, hi⟩ := match_rate S' S hz' hz j
    exact ⟨i, S'.decreasing.injective ((hf i).symm.trans hi.symm)⟩
  refine ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun i => ⟨hf i, ?_⟩⟩
  change W z i = W' z (f i)
  ext v
  rw [(S.rates z hz).test i v, (S'.rates z hz').test (f i) v, hf i]

/-- The sum of positive exponents counted with their multiplicities
is independent of the spectrum and the regular point used to read it. -/
theorem positive_sum_eq [NeZero μ] (S : TangentSpectrum μ T U lam W)
    (S' : TangentSpectrum μ T U' lam' W') (hx : x ∈ U) (hx' : x' ∈ U') :
    (∑ i : Fin k with 0 < lam i, lam i * Module.finrank ℝ (W x i)) =
      ∑ j : Fin k' with 0 < lam' j, lam' j * Module.finrank ℝ (W' x' j) := by
  obtain ⟨z, hz, hz'⟩ := (S.full.and S'.full).exists
  obtain ⟨e, he⟩ := S.reindex_at S' hz hz'
  apply Finset.sum_equiv e
  · intro i
    simp only [Finset.mem_filter, Finset.mem_univ, (he i).1]
  · intro i _
    rw [(he i).1, S.rank_eq hx hz i, (he i).2, S'.rank_eq hz' hx' (e i)]

end LedrappierYoung.TangentSpectrum
