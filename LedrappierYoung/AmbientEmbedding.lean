import LedrappierYoung.AmbientCharts

/-!
# A global embedding from uniformly sized local charts

A finite net provides coordinates for nearby pairs. Distances to the net
points separate pairs too far apart to be in a common chart.
-/

open Metric Set
open scoped NNReal

namespace LedrappierYoung

private theorem sup_embedding {X V : Type} [MetricSpace X] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {g : X → V} {K J : ℝ≥0}
    (hk : LipschitzWith K g) (hj : AntilipschitzWith J g) :
    ∃ (m : ℕ) (π : X → Fin m → ℝ) (K J : ℝ≥0), LipschitzWith K π ∧ AntilipschitzWith J π := by
  let m := Module.finrank ℝ V
  let e : V ≃L[ℝ] (Fin m → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [Module.finrank_pi, Fintype.card_fin])
  exact ⟨m, e ∘ g, _, _, e.lipschitzWith.comp hk, e.antilipschitzWith.comp hj⟩

/-- A uniform ball in every chart domain suffices for a finite-dimensional
bi-Lipschitz embedding of the entire compact space. -/
theorem AmbientCharts.embedding {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    {T : X ≃ X} {d : ℕ} {D : X → Set X} {p : X → X → EuclideanSpace ℝ (Fin d)}
    {f : X → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {B u : ℝ}
    (P : AmbientCharts T univ D p f B) (hu : 0 < u) (hball : ∀ x, closedBall x u ⊆ D x) :
    ∃ (m : ℕ) (π : X → Fin m → ℝ) (K J : ℝ≥0), LipschitzWith K π ∧ AntilipschitzWith J π := by
  classical
  obtain ⟨s, _, hs, hcover⟩ := finite_approx_of_totallyBounded
    (isCompact_univ : IsCompact (univ : Set X)).totallyBounded (u / 8) (by positivity)
  let _ : Fintype s := hs.fintype
  have hB := zero_le_one.trans P.size
  let b : ℝ≥0 := ⟨B, hB⟩
  have hlocal (z : s) : LipschitzOnWith b (p z) (D z) :=
    LipschitzOnWith.of_dist_le_mul (P.read z (mem_univ _))
  choose g hg he using fun z : s => (hlocal z).extend_finite_dimension
  let H (x : X) (z : s) := (g z x, dist x z.val)
  have hd (z : s) : LipschitzWith 1 (fun x : X => dist x z.val) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simpa using dist_dist_dist_le_left x y z.val
  let K := max (lipschitzExtensionConstant (EuclideanSpace ℝ (Fin d)) * b) 1
  have hH : LipschitzWith K H := by
    refine LipschitzWith.of_dist_le_mul fun x y =>
      (dist_pi_le_iff (mul_nonneg K.coe_nonneg dist_nonneg)).mpr fun z => ?_
    exact ((hg z).prodMk (hd z)).dist_le_mul x y
  refine sup_embedding hH (J := ⟨max B 2, hB.trans (le_max_left _ _)⟩)
    (AntilipschitzWith.of_le_mul_dist fun x y => ?_)
  change dist x y ≤ max B 2 * dist (H x) (H y)
  obtain ⟨z, hx⟩ : ∃ z : s, dist x z.val < u / 8 := by
    obtain ⟨z, hz, hx⟩ := mem_iUnion₂.mp (hcover (mem_univ x))
    exact ⟨⟨z, hz⟩, mem_ball.mp hx⟩
  have hD := dist_le_pi_dist (H x) (H y) z
  rw [Prod.dist_eq] at hD
  change max (dist (g z x) (g z y)) (dist (dist x z.val) (dist y z.val)) ≤ _ at hD
  by_cases hxy : dist x y < u / 2
  · have hxD : x ∈ D z := hball z (mem_closedBall.mpr (by linarith only [hx, hu]))
    have hyD : y ∈ D z := hball z (mem_closedBall.mpr (by
      linarith only [dist_triangle y x z.val, dist_comm y x, hx, hxy, hu]))
    have h := P.write z (mem_univ _) x hxD y hyD
    rw [he z hxD, he z hyD] at h
    exact h.trans (mul_le_mul (le_max_left _ _) ((le_max_left _ _).trans hD)
      dist_nonneg (hB.trans (le_max_left _ _)))
  · have h := (le_max_right _ _).trans hD
    rw [Real.dist_eq] at h
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right B (2 : ℝ)) dist_nonneg)
    linarith only [dist_triangle_right x y z.val, (abs_le.mp h).1, hx, le_of_not_gt hxy]

end LedrappierYoung
