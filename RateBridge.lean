import InvariantGraphs
import Information
import SmoothDynamics.EntropyDimension
import SmoothDynamics.ConditionalPlaques

/-!
# Recovering the dimension flags from conditional cylinder comparisons

The first criterion uses a single family of sets, with inclusions relative to
an atom. The main criterion works also for anisotropic flags. It compares
adjacent conditional ball masses with the masses of the corresponding
dynamically refined atoms. No local dimension or increment identity is an input.
The cylinder entropy rates can be obtained from a one-step chain rule and
information integral via Birkhoff. The geometric comparisons remain hypotheses.
-/

open MeasureTheory Filter Metric Set ErgodicTheory.Entropy
open SmoothDynamics.GrowthTransport SmoothDynamics.LocalDimension
open SmoothDynamics.EntropyDimension SmoothDynamics.ConditionalPlaques
open scoped Topology ENNReal

namespace InvariantGraphs.RateBridge

section Single
variable {X : Type} [MetricSpace X] [MeasurableSpace X] [StandardBorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {L : Label X} {χ h : ℝ}

/-- The inclusions need only hold inside the atom of the centre. In particular
the dynamical sets can have empty interior in the ambient space. -/
def SetRates (μ : Measure X) [IsProbabilityMeasure μ] (L : Label X) (χ h : ℝ) : Prop :=
  ∀ᵐ x ∂μ, ∃ (r s : ℕ → ℝ) (A : ℕ → Set X),
    HasRate r (-χ) ∧ HasRate s (-χ) ∧ HasRate (fun n => (L.law μ x).real (A n)) (-h) ∧
    ∀ᶠ n in atTop, r n ≤ s n ∧
      ball x (r n) ∩ {y | L.l y = L.l x} ⊆ A n ∧
      A n ∩ {y | L.l y = L.l x} ⊆ ball x (s n)

/-- Fill out the small inner ball off the atom, which changes no conditional mass. -/
theorem SetRates.dimension (H : SetRates μ L χ h) (hχ : 0 < χ) :
    ∀ᵐ x ∂μ, HasLocalDimension (L.law μ x) x (h / χ) := by
  filter_upwards [H, ae_same_label (μ := μ) L.meas] with x hx hx'
  obtain ⟨r, s, A, hr, hs, hm, hb⟩ := hx
  let V n := (A n ∩ {y | L.l y = L.l x}) ∪ ball x (r n)
  have hmass : (fun n => (L.law μ x).real (A n)) =ᶠ[atTop]
      (fun n => (L.law μ x).real (V n)) := by
    filter_upwards [hb] with n hn
    apply measureReal_congr
    filter_upwards [hx'] with y hy
    exact ⟨fun ha => Or.inl ⟨ha, hy⟩, fun hv =>
      hv.elim (fun ha => ha.1) (fun hball => hn.2.1 ⟨hball, hy⟩)⟩
  have hv : HasRate (fun n => (L.law μ x).real (V n)) (-h) := by
    refine ⟨?_, hm.2.congr' ?_⟩
    · filter_upwards [hm.1, hmass] with n hn he using hn.trans_eq he
    · filter_upwards [hmass] with n he
      exact congrArg (fun t => (n : ℝ)⁻¹ * Real.log t) he
  let := (L.disintegration μ).finite x
  apply localDimension_of_sets (D := V) hχ hr hs hv (.of_forall fun _ => subset_union_right)
  exact hb.mono fun _ hn => union_subset hn.2.2 (ball_subset_ball hn.1)

end Single

section Step

/-- Radii of a common exponential scale can fluctuate, and the comparisons
allow a subexponential loss. Here `a,b` are masses of refined atoms, and `u,v`
are the two conditional ball profiles. -/
def Relative (χ : ℝ) (u v : ℝ → ℝ) (a b : ℕ → ℝ) : Prop :=
  ∃ r s c : ℕ → ℝ, HasRate r (-χ) ∧ HasRate s (-χ) ∧ HasRate c 0 ∧
    (∀ᶠ n in atTop, u (r n) * b n ≤ c n * (v (s n) * a n)) ∧
    (∀ᶠ n in atTop, v (r n) * a n ≤ c n * (u (s n) * b n))

theorem rate_div {a b : ℕ → ℝ} {p q : ℝ} (ha : HasRate a p) (hb : HasRate b q) :
    HasRate (fun n => a n / b n) (p - q) := by
  refine ⟨(ha.1.and hb.1).mono fun _ hn => div_pos hn.1 hn.2, (ha.2.sub hb.2).congr' ?_⟩
  filter_upwards [ha.1, hb.1] with n hn hn'
  rw [Real.log_div hn.ne' hn'.ne', mul_sub]

theorem Relative.next {χ h₀ h₁ d : ℝ} {u v : ℝ → ℝ} {a b : ℕ → ℝ}
    (H : Relative χ u v a b) (hχ : 0 < χ) (hu : HasExponent u d) (hv : Monotone v)
    (ha : HasRate a (-h₀)) (hb : HasRate b (-h₁)) :
    HasExponent v (d + (h₁ - h₀) / χ) := by
  obtain ⟨r, s, c, hr, hs, hc, hl, hh⟩ := H
  have hlo := rate_div hb (hc.mul ha)
  have hhi := rate_div (hc.mul hb) ha
  rw [zero_add, neg_sub_neg, ← neg_sub] at hlo hhi
  apply exponent_of_relative_bounds hu hv hχ hr hs hlo hhi
  · filter_upwards [hl, hc.1, ha.1] with n hn hcn han
    rw [← mul_div_assoc, div_le_iff₀ (mul_pos hcn han), mul_left_comm]
    exact hn
  · filter_upwards [hh, ha.1] with n hn han
    rw [← mul_div_assoc, le_div_iff₀ han, mul_left_comm]
    exact hn

end Step

section Flag

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [StandardBorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X} {L : ℕ → Label X}
  {q : ℕ} {χ h : ℕ → ℝ}

/-- At level zero both profiles are the constant one. Each positive level
uses its own disintegration and the actual atom of the iterated observation. -/
noncomputable def cylinder (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X)
    (L : ℕ → Label X) (i : ℕ) (x : X) (n : ℕ) : ℝ :=
  if i = 0 then 1 else
    ((L i).law μ x).real {y | (L i).l (T^[n] y) = (L i).l (T^[n] x)}

omit [MetricSpace X] in
/-- Actual conditional decay from ergodicity, refinement and the one-step supremum. -/
theorem cylinder_rate {i : ℕ} {p : ℝ} (hT : Ergodic T μ) (hi : 1 ≤ i)
    (H : ObservationData μ T (L i) p) :
    ∀ᵐ x ∂μ, HasRate (cylinder μ T L i x) (-p) := by
  have h := ConcreteEntropy.OneStep.rate hT (L i).meas H.inc H.step
  filter_upwards [h] with x hx
  have he : cylinder μ T L i x = SmoothDynamics.ConditionalCylinder.mass μ T (L i).l x := by
    funext n
    unfold cylinder
    rw [ite_eq_right (Nat.ne_of_gt hi)]
    rfl
  rwa [he]

noncomputable def balls (μ : Measure X) [IsProbabilityMeasure μ]
    (L : ℕ → Label X) (i : ℕ) (x : X) (r : ℝ) : ℝ :=
  if i = 0 then 1 else ((L i).law μ x).real (ball x r)

/-- A conditional Shannon–McMillan rate at each positive level and a
geometric comparison between successive levels at the slower rate. -/
structure Rates (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X)
    (L : ℕ → Label X) (q : ℕ) (χ h : ℕ → ℝ) : Prop where
  mass : ∀ i, 1 ≤ i → i ≤ q → ∀ᵐ x ∂μ, HasRate (cylinder μ T L i x) (-(h i))
  compare : ∀ i, i < q → ∀ᵐ x ∂μ,
    Relative (χ (i+1)) (balls μ L i x) (balls μ L (i+1) x)
      (cylinder μ T L i x) (cylinder μ T L (i+1) x)

theorem Rates.mass_at (R : Rates μ T L q χ h) (i : ℕ) (hi : i ≤ q) :
    ∀ᵐ x ∂μ, HasRate (cylinder μ T L i x) (-dimProfile h i) := by
  by_cases h0 : i = 0
  · subst i
    exact Eventually.of_forall fun x => by
      unfold cylinder
      simpa [dimProfile] using hasRate_const (zero_lt_one : (0 : ℝ) < 1)
  · simpa [dimProfile, h0] using R.mass i (Nat.one_le_iff_ne_zero.mpr h0) hi

/-- Existence is proved by induction before selecting any exponents. -/
theorem Rates.exists_exponent (R : Rates μ T L q χ h)
    (hχ : ∀ i, 1 ≤ i → i ≤ q → 0 < χ i) (i : ℕ) (hi : i ≤ q) :
    ∃ e : ℝ, ∀ᵐ x ∂μ, HasExponent (balls μ L i x) e := by
  induction i with
  | zero =>
    refine ⟨0, Eventually.of_forall fun _ => ?_⟩
    simp [HasExponent, balls]
  | succ i ih =>
    obtain ⟨e, he⟩ := ih (Nat.le_of_succ_le hi)
    refine ⟨e + (dimProfile h (i+1) - dimProfile h i) / χ (i+1), ?_⟩
    filter_upwards [he, R.compare i hi, R.mass_at i (Nat.le_of_succ_le hi),
      R.mass_at (i+1) hi] with x hx hcmp ha hb
    apply hcmp.next (hχ (i+1) (by omega) hi) hx _ ha hb
    let := ((L (i+1)).disintegration μ).finite x
    unfold balls
    simp only [Nat.succ_ne_zero, ite_false]
    exact fun _ _ hr => measureReal_mono (ball_subset_ball hr)

/-- Any existing dimension profile is forced to satisfy the increment
formula by the same geometric comparisons. -/
theorem Rates.increment (R : Rates μ T L q χ h)
    (hχ : ∀ i, 1 ≤ i → i ≤ q → 0 < χ i)
    {δ : ℕ → ℝ} (hδ : ∀ i, i ≤ q → ∀ᵐ x ∂μ, HasExponent (balls μ L i x) (dimProfile δ i))
    (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ q) :
    dimProfile h i - dimProfile h (i - 1) =
      χ i * (dimProfile δ i - dimProfile δ (i - 1)) := by
  cases i with
  | zero => omega
  | succ i =>
    obtain ⟨x, hu, hv, ha, hb, hcmp⟩ := ((hδ i (Nat.le_of_succ_le hi')).and
      ((hδ (i+1) hi').and ((R.mass_at i (Nat.le_of_succ_le hi')).and
        ((R.mass_at (i+1) hi').and (R.compare i hi'))))).exists
    obtain ⟨r, s, c, hr, hs, hc, hl, hh⟩ := hcmp
    exact entropy_increment hu hv (hχ _ hi hi') hr hs ha hb hc hl hh

/-- Select the a.e. exponents at all cuts. Level zero has exponent zero. -/
theorem Rates.realize (R : Rates μ T L q χ h)
    (hχ : ∀ i, 1 ≤ i → i ≤ q → 0 < χ i) :
    ∃ δ : ℕ → ℝ, (∀ i, 1 ≤ i → i ≤ q →
      ∀ᵐ x ∂μ, HasLocalDimension ((L i).law μ x) x (δ i)) ∧
      ∀ i, 1 ≤ i → i ≤ q → dimProfile h i - dimProfile h (i - 1) =
        χ i * (dimProfile δ i - dimProfile δ (i - 1)) := by
  choose δ hδ using R.exists_exponent hχ
  let g i := if hi : i ≤ q then δ i hi else 0
  refine ⟨g, ?_, R.increment hχ ?_⟩
  · intro i hi hi'
    have he := hδ i hi'
    unfold balls at he
    simpa [g, hi', Nat.ne_of_gt hi, HasLocalDimension] using he
  · intro i hi
    by_cases h0 : i = 0
    · subst i
      exact Eventually.of_forall fun _ => by simp [dimProfile, HasExponent, balls]
    simpa [dimProfile, g, hi, h0] using hδ i hi

end Flag
end InvariantGraphs.RateBridge
