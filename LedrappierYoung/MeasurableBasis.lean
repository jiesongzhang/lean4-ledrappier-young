import ErgodicTheory.TwoSided.MeasurableInf

/-!
# Measurable orthonormal bases on each rank stratum

Select a nonzero column of the orthogonal projection and normalize it.
Iterate on the intersection with its orthogonal complement. The selection
is defined everywhere, including points where the rank is smaller than
the required number of vectors.
-/

open ErgodicTheory Set Module
open scoped RealInnerProductSpace Matrix.Norms.L2Operator

namespace LedrappierYoung

variable {X : Type} [MeasurableSpace X] {d : ℕ}
    {E : X → Submodule ℝ (EuclideanSpace ℝ (Fin d))}

/-- Select a unit vector in each nonzero subspace and zero in the zero subspace. -/
theorem measurable_unit_vector (hE : MeasurableSubspace E) :
    ∃ v : X → EuclideanSpace ℝ (Fin d), Measurable v ∧
      ∀ x, v x ∈ E x ∧ (E x ≠ ⊥ → ‖v x‖ = 1) := by
  classical
  let col (i : Fin d) (x : X) := (E x).starProjection (EuclideanSpace.single i (1 : ℝ))
  have hm (i : Fin d) : Measurable (col i) := measurable_orthProjMatrix_iff.mp hE i
  have select (s : Finset (Fin d)) :
      ∃ u : X → EuclideanSpace ℝ (Fin d), Measurable u ∧
        ∀ x, u x ∈ E x ∧ (u x = 0 → ∀ i ∈ s, col i x = 0) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, measurable_const, fun x => ⟨(E x).zero_mem, by simp⟩⟩
    | @insert i s _ ih =>
      obtain ⟨u, hu, h⟩ := ih
      refine ⟨fun x => if col i x = 0 then u x else col i x,
        Measurable.ite (measurableSet_eq_fun (hm i) measurable_const) hu (hm i), ?_⟩
      intro x
      dsimp only
      split
      · rename_i hi
        refine ⟨(h x).1, fun hx j hj => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hi
        · exact (h x).2 hx j hj
      · rename_i hi
        exact ⟨(E x).starProjection_apply_mem _, fun hx => (hi hx).elim⟩
  obtain ⟨u, hu, h⟩ := select Finset.univ
  refine ⟨fun x => ‖u x‖⁻¹ • u x, hu.norm.inv.smul hu,
    fun x => ⟨(E x).smul_mem _ (h x).1, fun hx => ?_⟩⟩
  have hne : u x ≠ 0 := by
    intro hz
    have hmat : orthProjMatrix (E x) = 0 := by
      ext i j
      rw [orthProjMatrix_apply]
      have hj := (h x).2 hz j (Finset.mem_univ _)
      unfold col at hj
      rw [hj]
      rfl
    have hproj : (E x).starProjection = 0 := by
      have he := congrArg (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)) hmat
      rwa [orthProjMatrix, StarAlgEquiv.apply_symm_apply, map_zero] at he
    apply hx
    refine (E x).eq_bot_iff.mpr fun y hy => ?_
    rw [← Submodule.starProjection_eq_self_iff.mpr hy, hproj]
    rfl
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]

private theorem measurable_perp {v : X → EuclideanSpace ℝ (Fin d)} (hv : Measurable v) :
    MeasurableSubspace fun x => (ℝ ∙ v x)ᗮ := by
  apply measurable_orthProjMatrix_iff.mpr
  intro j
  let w := EuclideanSpace.single j (1 : ℝ)
  have hi : Measurable fun x => inner ℝ (v x) w :=
    continuous_inner.measurable.comp (hv.prodMk measurable_const)
  simp only [Submodule.starProjection_orthogonal, sub_apply,
    ContinuousLinearMap.id_apply, Submodule.starProjection_singleton]
  exact measurable_const.sub ((hi.div (hv.norm.pow_const 2)).smul hv)

private theorem onb_cons {m : ℕ} {v : EuclideanSpace ℝ (Fin d)}
    {e : Fin m → EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) (he : Orthonormal ℝ e)
    (ho : ∀ i, e i ∈ (ℝ ∙ v)ᗮ) :
    Orthonormal ℝ (Fin.cons v e : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) := by
  rw [orthonormal_iff_ite]
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · simp [hv]
  · rename_i j
    simpa [Ne.symm (Fin.succ_ne_zero j)] using
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (ho j)
  · rename_i i
    simpa using Submodule.mem_orthogonal_singleton_iff_inner_left.mp (ho i)
  · rename_i i j
    simpa using orthonormal_iff_ite.mp he i j

/-- For every prescribed rank there is a measurable list of vectors which
is an orthonormal basis at every point of that rank. -/
theorem measurable_onb (hE : MeasurableSubspace E) (m : ℕ) :
    ∃ e : X → Fin m → EuclideanSpace ℝ (Fin d), (∀ i, Measurable fun x => e x i) ∧
      ∀ x, finrank ℝ (E x) = m →
        Orthonormal ℝ (e x) ∧ Submodule.span ℝ (range (e x)) = E x := by
  induction m generalizing E with
  | zero =>
    refine ⟨fun _ => Fin.elim0, fun i => i.elim0, fun x hx => ?_⟩
    refine ⟨orthonormal_iff_ite.mpr fun i => i.elim0, ?_⟩
    rw [range_eq_empty, Submodule.span_empty, Submodule.finrank_eq_zero.mp hx]
  | succ m ih =>
    obtain ⟨v, hv, hm⟩ := measurable_unit_vector hE
    obtain ⟨e, he, he'⟩ := ih ((measurable_perp hv).inf hE)
    refine ⟨fun x => Fin.cons (v x) (e x), ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa only [Fin.cons_zero] using hv
      | succ j => simpa only [Fin.cons_succ] using he j
    intro x hx
    have hn := (hm x).2 fun h => (Nat.succ_ne_zero m) (hx.symm.trans
      (Submodule.finrank_eq_zero.mpr h))
    have hne : v x ≠ 0 := norm_ne_zero_iff.mp (hn ▸ one_ne_zero)
    have hle := (Submodule.span_singleton_le_iff_mem _ _).mpr (hm x).1
    have hd := Submodule.finrank_add_inf_finrank_orthogonal' hle (n := m)
      (by rw [finrank_span_singleton hne, hx, Nat.add_comm])
    obtain ⟨ho, hs⟩ := he' x hd
    refine ⟨onb_cons hn ho fun i => ?_, ?_⟩
    · have hmem : e x i ∈ Submodule.span ℝ (range (e x)) :=
        Submodule.subset_span (mem_range_self i)
      rw [hs] at hmem
      exact hmem.1
    · rw [Fin.range_cons, Submodule.span_insert, hs,
        Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hle]

end LedrappierYoung
