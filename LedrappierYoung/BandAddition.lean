import LedrappierYoung.AngleControl

/-!
# Adding three complementary bands

An isometric parametrization of each band gives a linear chart on the
product with the maximum norm. Its inverse norm is controlled by the
largest of the three complementary projection bounds.
-/

namespace LedrappierYoung

variable {S W V : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {d k : ℕ}

local notation "D" => EuclideanSpace ℝ (Fin d)

/-- Addition of three parametrized bands in the ambient Euclidean space. -/
noncomputable def bandSum (a : S →L[ℝ] D) (b : W →L[ℝ] D) (c : V →L[ℝ] D) :
    (S × W × V) →L[ℝ] D :=
  a.coprod (b.coprod c)

@[simp] theorem bandSum_apply (a : S →L[ℝ] D) (b : W →L[ℝ] D) (c : V →L[ℝ] D)
    (p : S × W × V) :
    bandSum a b c p = a p.1 + (b p.2.1 + c p.2.2) := rfl

/-- Vectors from a disjoint set of indices lie in the complementary sum. -/
private theorem band_mem_compl {E : Fin k → Submodule ℝ D} {I J : Finset (Fin k)}
    (h : Disjoint I J) {v : D} (hv : v ∈ ⨆ j ∈ J, E j) : v ∈ ⨆ i ∈ Iᶜ, E i := by
  have hsub : J ⊆ Iᶜ := Finset.subset_compl_iff_disjoint_left.mpr h
  have hle : (⨆ j ∈ J, E j) ≤ ⨆ i ∈ Iᶜ, E i :=
    iSup₂_le fun j hj => le_iSup₂ (f := fun i (_ : i ∈ Iᶜ) => E i) j (hsub hj)
  exact hle hv

/-- Addition of three isometric parametrizations of complementary bands is
bijective with forward norm at most three and inverse norm at most C.
Any of the three bands may be zero. -/
theorem bandSum_estimates {C : ℝ} (E : Fin k → Submodule ℝ D) (hE : DirectSum.IsInternal E)
    (I J K : Finset (Fin k)) (hIJ : Disjoint I J) (hIK : Disjoint I K)
    (hJK : Disjoint J K) (hu : I ∪ J ∪ K = Finset.univ)
    (hangle : ∀ L : Finset (Fin k), ∀ v ∈ (⨆ i ∈ L, E i), ∀ w ∈ (⨆ i ∈ Lᶜ, E i),
      ‖v‖ ≤ C * ‖v + w‖)
    (a : S →L[ℝ] D) (b : W →L[ℝ] D) (c : V →L[ℝ] D)
    (ha : ∀ u, ‖a u‖ = ‖u‖) (hb : ∀ u, ‖b u‖ = ‖u‖) (hc : ∀ u, ‖c u‖ = ‖u‖)
    (ra : LinearMap.range a.toLinearMap = ⨆ i ∈ I, E i)
    (rb : LinearMap.range b.toLinearMap = ⨆ i ∈ J, E i)
    (rc : LinearMap.range c.toLinearMap = ⨆ i ∈ K, E i) :
    Function.Bijective (bandSum a b c) ∧
      ∀ p, ‖bandSum a b c p‖ ≤ 3 * ‖p‖ ∧ ‖p‖ ≤ C * ‖bandSum a b c p‖ := by
  have lower (p : S × W × V) : ‖p‖ ≤ C * ‖bandSum a b c p‖ := by
    have hx : a p.1 ∈ ⨆ i ∈ I, E i := ra ▸ LinearMap.mem_range_self a.toLinearMap _
    have hy : b p.2.1 ∈ ⨆ i ∈ J, E i := rb ▸ LinearMap.mem_range_self b.toLinearMap _
    have hz : c p.2.2 ∈ ⨆ i ∈ K, E i := rc ▸ LinearMap.mem_range_self c.toLinearMap _
    rw [Prod.norm_def, Prod.norm_def, ← ha, ← hb, ← hc, bandSum_apply]
    refine max_le ?_ (max_le ?_ ?_)
    · exact hangle I _ hx _ (Submodule.add_mem _ (band_mem_compl hIJ hy) (band_mem_compl hIK hz))
    · rw [add_left_comm]
      exact hangle J _ hy _ (Submodule.add_mem _
        (band_mem_compl hIJ.symm hx) (band_mem_compl hJK hz))
    · rw [← add_assoc, add_comm _ (c _)]
      exact hangle K _ hz _ (Submodule.add_mem _
        (band_mem_compl hIK.symm hx) (band_mem_compl hJK.symm hy))
  refine ⟨⟨?_, ?_⟩, fun p => ⟨?_, lower p⟩⟩
  · intro p q hpq
    have h := lower (p - q)
    rw [map_sub, hpq, sub_self, norm_zero, mul_zero] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
  · apply (LinearMap.range_eq_top (f := (bandSum a b c).toLinearMap)).mp
    rw [bandSum, ContinuousLinearMap.range_coprod, ContinuousLinearMap.range_coprod,
      ra, rb, rc, ← sup_assoc, ← Finset.iSup_union, ← Finset.iSup_union, hu]
    simpa using hE.submodule_iSup_eq_top
  · rw [bandSum_apply]
    refine (norm_add_le _ _).trans ((add_le_add le_rfl (norm_add_le _ _)).trans ?_)
    rw [ha, hb, hc]
    linarith only [norm_fst_le p, norm_snd_le p, norm_fst_le p.2, norm_snd_le p.2]

end LedrappierYoung
