import LedrappierYoung.FrameSelection

/-!
# Jointly measurable inverses of linear maps

Search a fixed countable dense set for approximate preimages. Continuity
of each inverse gives pointwise convergence without any uniform bound
on the inverse norms or any topology on the parameter space.
-/

open Filter
open scoped Topology

namespace LedrappierYoung

variable {X E V : Type} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]

/-- Invert a measurable family on the measurable set where bijectivity
is known. The inverse is extended by the zero map outside that set. -/
theorem measurable_inverse {U : Set X} {F : X → E →L[ℝ] V}
    (hu : MeasurableSet U) (hf : Measurable fun a : X × E => F a.1 a.2)
    (hb : ∀ x ∈ U, Function.Bijective (F x)) :
    ∃ G : X → V →L[ℝ] E, (Measurable fun a : X × V => G a.1 a.2) ∧
      ∀ x ∈ U, Function.LeftInverse (G x) (F x) ∧ Function.RightInverse (G x) (F x) := by
  classical
  let f (x : X) (hx : x ∈ U) : E ≃L[ℝ] V :=
    (LinearEquiv.ofBijective (F x).toLinearMap (hb x hx)).toContinuousLinearEquiv
  let G (x : X) : V →L[ℝ] E :=
    if hx : x ∈ U then (f x hx).symm.toContinuousLinearMap else 0
  have hi (x : X) (hx : x ∈ U) :
      Function.LeftInverse (G x) (F x) ∧ Function.RightInverse (G x) (F x) := by
    simp only [G, dite_eq_left hx]
    exact ⟨(f x hx).symm_apply_apply, (f x hx).apply_symm_apply⟩
  refine ⟨G, ?_, hi⟩
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq E
  let p (n : ℕ) (a : X × V) (k : ℕ) :=
    a.1 ∈ U → dist a.2 (F a.1 (d k)) < 1 / ((n : ℝ) + 1)
  have hp (n : ℕ) (a : X × V) : ∃ k, p n a k := by
    by_cases hx : a.1 ∈ U
    · have h := (hb _ hx).2.denseRange.comp hd (F a.1).continuous
      obtain ⟨k, hk⟩ := h.exists_dist_lt a.2 (show 0 < 1 / ((n : ℝ) + 1) by positivity)
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  let v (n : ℕ) (a : X × V) := d (Nat.find (hp n a))
  have hm (n : ℕ) : Measurable (v n) := by
    refine (measurable_of_countable d).comp (measurable_find (hp n) fun k => ?_)
    exact (hu.preimage measurable_fst).imp (measurableSet_lt
      (measurable_snd.dist (hf.comp (measurable_fst.prodMk measurable_const))) measurable_const)
  refine measurable_of_tendsto_metrizable
    (fun n => (hm n).indicator (hu.preimage measurable_fst)) (tendsto_pi_nhds.mpr ?_)
  intro a
  by_cases hx : a.1 ∈ U
  · have ht : Tendsto (fun n => F a.1 (v n a)) atTop (𝓝 a.2) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      rw [dist_comm]
      exact (Nat.find_spec (hp n a) hx).le
    have he : ∀ n, G a.1 (F a.1 (v n a)) = v n a := fun _ => (hi _ hx).1 _
    simpa only [Set.indicator_of_mem (show a ∈ Prod.fst ⁻¹' U from hx), Function.comp_def, he]
      using ((G a.1).continuous.tendsto a.2).comp ht
  · simp only [Set.indicator_of_notMem (show a ∉ Prod.fst ⁻¹' U from hx), G,
      dite_eq_right hx, zero_apply]
    exact tendsto_const_nhds

end LedrappierYoung
