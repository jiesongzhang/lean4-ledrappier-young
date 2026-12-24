import LedrappierYoung.ReferenceCharts

/-!
# Changing ambient charts to splitting coordinates

The synthesis map sends the unit ball of the three blocks into the
ambient ball of radius three. Its inverse may grow along the past orbit.
Only the estimate for reading coordinates incurs that growth.
-/

open Metric Set

namespace LedrappierYoung

variable {X V : Type} [MeasurableSpace X] [MetricSpace X]
    [NormedAddCommGroup V] [MeasurableSpace V]

/-- Local charts in a fixed ambient space with a uniform bound for both
changes of coordinates. The map `f x` describes one backward step. -/
structure AmbientCharts (T : X ≃ X) (U : Set X) (d : X → Set X)
    (p : X → X → V) (f : X → V → V) (B : ℝ) : Prop where
  past : Measurable T.symm
  coord : Measurable (Function.uncurry p)
  maps : Measurable (Function.uncurry f)
  size : 1 ≤ B
  origin : ∀ x ∈ U, x ∈ d x ∧ p x x = 0
  covers : ∀ x ∈ U, closedBall (0 : V) 3 ⊆ p x '' d x
  step : ∀ x ∈ U, ∀ a ∈ d x, ∀ b ∈ d (T.symm x),
    f x (p x a) = p (T.symm x) b ↔ T.symm a = b
  read : ∀ x ∈ U, ∀ a ∈ d x, ∀ b ∈ d x, dist (p x a) (p x b) ≤ B * dist a b
  write : ∀ x ∈ U, ∀ a ∈ d x, ∀ b ∈ d x, dist a b ≤ B * dist (p x a) (p x b)

variable {S W Z : Type} [NormedSpace ℝ V]
    [NormedAddCommGroup S] [NormedAddCommGroup W] [NormedAddCommGroup Z]
    [NormedSpace ℝ S] [NormedSpace ℝ W] [NormedSpace ℝ Z]
    [MeasurableSpace S] [MeasurableSpace W] [MeasurableSpace Z]
    {T : X ≃ X} {U : Set X} {d : X → Set X} {p : X → X → V} {f : X → V → V}
    {B : ℝ} {D : X → W ≃L[ℝ] W} {H : X → Z ≃L[ℝ] Z}

local notation "E" => S × W × Z

/-- Transport ambient charts through the splitting at each centre.
The bound for writing points is uniform, while the bound for reading
coordinates has arbitrarily small exponential loss. -/
theorem AmbientCharts.transfer {L : X → E →L[ℝ] V} {G : X → V →L[ℝ] E}
    (h : AmbientCharts T U d p f B)
    (hL : Measurable fun q : X × E => L q.1 q.2)
    (hG : Measurable fun q : X × V => G q.1 q.2)
    (hinv : ∀ x ∈ U, Function.LeftInverse (G x) (L x) ∧ Function.RightInverse (G x) (L x))
    (hu : ∀ x, T x ∈ U ↔ x ∈ U) (hb : ∀ x ∈ U, ‖L x‖ ≤ 3)
    (hang : ∀ θ > 0, ∃ C : X → ℝ, Measurable C ∧ (∀ x, 1 ≤ C x) ∧
      ∀ x ∈ U, ∀ n : ℕ, ‖G (T.symm^[n] x)‖ ≤ C x * scale θ n)
    (hmid : Measurable fun q : X × W => (D q.1).symm q.2)
    (hslow : Measurable fun q : X × Z => (H q.1).symm q.2) :
    ∀ θ > 0, ∃ C : X → ℝ, RawCharts T U d (fun x a => G x (p x a))
      (fun x v => G (T.symm x) (f x (L x v))) D H C (3 * B) θ := by
  have hpast : MapsTo T.symm U U := by
    intro x hx
    rwa [← hu, T.apply_symm_apply]
  have hB : 0 ≤ B := zero_le_one.trans h.size
  intro θ hθ
  obtain ⟨C, hC, hc, hbound⟩ := hang θ hθ
  refine ⟨fun x => max (3 * B) (B * C x), h.past, ?_, ?_, hmid, hslow,
    measurable_const.max (hC.const_mul B), by linarith only [h.size],
    fun x => le_max_left _ _, hθ.le, ?_, ?_, ?_, ?_, ?_⟩
  · exact hG.comp (measurable_fst.prodMk h.coord)
  · exact hG.comp ((h.past.comp measurable_fst).prodMk
      (h.maps.comp (measurable_fst.prodMk hL)))
  · intro x hx
    obtain ⟨hd, hp⟩ := h.origin x hx
    exact ⟨hd, by rw [hp, map_zero]⟩
  · intro x hx v hv
    rw [mem_closedBall, dist_zero_right] at hv
    have hl : L x v ∈ closedBall (0 : V) 3 := by
      rw [mem_closedBall, dist_zero_right]
      exact ((L x).le_opNorm_of_le hv).trans (by rw [mul_one]; exact hb x hx)
    obtain ⟨a, ha, hv'⟩ := h.covers x hx hl
    exact ⟨a, ha, (congrArg (G x) hv').trans ((hinv x hx).1 v)⟩
  · intro x hx a ha b hb'
    rw [(hinv x hx).2 (p x a), (hinv _ (hpast hx)).2.injective.eq_iff]
    exact h.step x hx a ha b hb'
  · intro x hx n y a ha b hb'
    have hy : y ∈ U := hpast.iterate n hx
    calc
      _ ≤ ‖G y‖ * dist (p y a) (p y b) := (G y).dist_le_opNorm _ _
      _ ≤ C x * scale θ n * (B * dist a b) := mul_le_mul (hbound x hx n)
        (h.read y hy a ha b hb') dist_nonneg (mul_nonneg (zero_le_one.trans (hc x))
          (scale_pos _ _).le)
      _ = B * C x * scale θ n * dist a b := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (scale_pos _ _).le) dist_nonneg
  · intro x hx a ha b hb'
    have hl := (L x).dist_le_opNorm (G x (p x a)) (G x (p x b))
    rw [(hinv x hx).2 (p x a), (hinv x hx).2 (p x b)] at hl
    refine (h.write x hx a ha b hb').trans ?_
    rw [mul_comm 3 B, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (hl.trans (mul_le_mul_of_nonneg_right (hb x hx) dist_nonneg)) hB

end LedrappierYoung
