import LedrappierYoung.NormalizedChart

/-!
# Raw coordinate charts along a reference orbit

The forward coordinate distortion may grow along the reference orbit.
When two centres use the same reference their charts agree. The
tracking test is formulated entirely in the original coordinates.
-/

open MeasureTheory Metric Set

namespace LedrappierYoung

variable {X S W V : Type} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup S] [NormedAddCommGroup W] [NormedAddCommGroup V]
    [NormedSpace ℝ S] [NormedSpace ℝ W] [NormedSpace ℝ V]
    {T : X ≃ X} {U Y : Set X} {A P : X → S ≃L[ℝ] S}
    {D Q : X → W ≃L[ℝ] W} {H R : X → V ≃L[ℝ] V} {J r : X → ℝ}
    {c b σ ξ χ l ν δ η ε α K M : ℝ}

local notation "E" => S × W × V
variable {d : X → Set X} {p : X → X → S × W × V} {f : X → S × W × V → S × W × V} {z : X → X} {Z : Set X}
    {u v w : ℝ}
variable [MetricSpace X] [MeasurableSpace S] [MeasurableSpace W] [MeasurableSpace V]
    [BorelSpace S] [BorelSpace W] [BorelSpace V] {C : X → ℝ} {B θ g : ℝ}
    {pairs : X → X → Prop}

/-- Local changes of coordinates before Lyapunov normalization. -/
structure RawCharts (T : X ≃ X) (U : Set X) (d : X → Set X) (p : X → X → E)
    (f : X → E → E) (D : X → W ≃L[ℝ] W) (H : X → V ≃L[ℝ] V)
    (C : X → ℝ) (B θ : ℝ) : Prop where
  past : Measurable T.symm
  coord : Measurable (Function.uncurry p)
  maps : Measurable (Function.uncurry f)
  mid : Measurable fun a : X × W => (D a.1).symm a.2
  slow : Measurable fun a : X × V => (H a.1).symm a.2
  cost : Measurable C
  size : 1 ≤ B
  bound : ∀ x, B ≤ C x
  loss : 0 ≤ θ
  origin : ∀ x ∈ U, x ∈ d x ∧ p x x = 0
  covers : ∀ x ∈ U, closedBall (0 : E) 1 ⊆ p x '' d x
  step : ∀ x ∈ U, ∀ a ∈ d x, ∀ b ∈ d (T.symm x),
    f x (p x a) = p (T.symm x) b ↔ T.symm a = b
  read : ∀ x ∈ U, ∀ n : ℕ, let y := T.symm^[n] x
    ∀ a ∈ d y, ∀ b ∈ d y, dist (p y a) (p y b) ≤ C x * scale θ n * dist a b
  write : ∀ x ∈ U, ∀ a ∈ d x, ∀ b ∈ d x, dist a b ≤ B * dist (p x a) (p x b)

/-- Compare x with the reference z(x) at its own past radii. -/
def Follows (T : X ≃ X) (d : X → Set X) (p : X → X → E) (r : X → ℝ)
    (z x : X) : Prop :=
  ∀ n : ℕ, let y := T.symm^[n] z
    T.symm^[n] x ∈ d y ∧ ‖p y (T.symm^[n] x)‖ ≤ (r y)^2 / 4

omit [MetricSpace X] [NormedSpace ℝ S] [NormedSpace ℝ W] [NormedSpace ℝ V]
    [MeasurableSpace S] [MeasurableSpace W] [MeasurableSpace V]
    [BorelSpace S] [BorelSpace W] [BorelSpace V] in
theorem RegularScale.follows_self (L : RegularScale μ T Y J r M α ε η)
    (h : ∀ x ∈ Y, x ∈ d x ∧ p x x = 0) {x} (hx : x ∈ Y) :
    Follows T d p r x x := by
  intro n
  obtain ⟨hd, hp⟩ := h _ (L.mem hx n)
  exact ⟨hd, by rw [hp, norm_zero]; positivity⟩

omit [MetricSpace X] in
theorem joint_measurable
    (hP : NormalBlock T Y A P J r c u) (hQ : NormalBlock T Y D Q J r (-χ) v)
    (hR : NormalBlock T Y H R J r b w) :
    (Measurable fun a : X × E => jointFrame P Q R a.1 a.2) ∧
    (Measurable fun a : X × E => (jointFrame P Q R a.1).symm a.2) := by
  constructor
  · exact (hP.read.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
      ((hQ.read.comp (measurable_fst.prodMk measurable_snd.snd.fst)).prodMk
        (hR.read.comp (measurable_fst.prodMk measurable_snd.snd.snd)))
  · exact (hP.write.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
      ((hQ.write.comp (measurable_fst.prodMk measurable_snd.snd.fst)).prodMk
        (hR.write.comp (measurable_fst.prodMk measurable_snd.snd.snd)))

omit [MetricSpace X] in
theorem NormalBlock.measurable_inverse {k : ℝ} (h : NormalBlock T Y D Q J r k v)
    (ht : Measurable T.symm) (hd : Measurable fun a : X × W => (D a.1).symm a.2) :
    Measurable fun a : X × W => (adaptedStep T D Q a.1).symm a.2 :=
  h.read.comp (measurable_fst.prodMk (hd.comp (measurable_fst.prodMk
    (h.write.comp ((ht.comp measurable_fst).prodMk measurable_snd)))))

end LedrappierYoung
