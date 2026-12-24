import LedrappierYoung.BinaryCoordinate
import LedrappierYoung.FastExample
import LedrappierYoung.TransverseRank
import LedrappierYoung.Adapted

/-!
# An individual entropy bound for the binary slow shift

Encode only the slow future in a single real coordinate. The strict past
is already known from the coarse plaque. Bases strictly larger than two
give injective expansions, and the entropy estimate takes the infimum
over these bases.
-/

open MeasureTheory InvariantGraphs InvariantGraphs.ShiftModel
open InvariantGraphs.LedrappierYoung ErgodicTheory.Entropy Set

namespace LedrappierYoung.Fast.ShiftExample

attribute [local instance] PiNat.metricSpace

variable {A : Type} [TopologicalSpace A] [DiscreteTopology A] [Fintype A]
    [MeasurableSpace A] [BorelSpace A] [StandardBorelSpace A]
    {μ : Measure (Space A × Space Bool)} [IsProbabilityMeasure μ]
    {k : ℕ} {a : Space A × Space Bool → Fin k → Bool} {L : ℕ → Label (Space A × Space Bool)}
    (H : Tower μ (system A Bool) (1/32) (1/32) rates 2 a L)
include H

omit [Fintype A] [BorelSpace A] [StandardBorelSpace A] [IsProbabilityMeasure μ] in
private theorem current (x y : Space A × Space Bool) (he : (L 2).l x = (L 2).l y) :
    x.2.1 0 = y.2.1 0 ∧ x.2.2 0 = y.2.2 0 := by
  have hd : dist x y < 1 / 32 := H.fine x y (congrFun ((labels H x y).1.mp he) 0)
  simp only [Prod.dist_eq, max_lt_iff] at hd
  constructor
  · exact PiNat.apply_eq_of_dist_lt (n := 0) (hd.2.1.trans (by norm_num)) le_rfl
  · exact PiNat.apply_eq_of_dist_lt (n := 0) (hd.2.2.trans (by norm_num)) le_rfl

omit [Fintype A] [BorelSpace A] [StandardBorelSpace A] [IsProbabilityMeasure μ] in
private theorem slow_past (x y : Space A × Space Bool) (he : (L 2).l x = (L 2).l y) :
    x.2.2 = y.2.2 := by
  funext n
  induction n generalizing x y with
  | zero => exact (current H x y he).2
  | succ n ih =>
    let T := system A Bool
    have h : (L 2).l (T.symm x) = (L 2).l (T.symm y) :=
      ((H.step 2 (by decide) le_rfl (T.symm x) (T.symm y)).mp (by
        simpa only [T, Equiv.apply_symm_apply] using he)).2
    exact ih _ _ h

omit [Fintype A] [BorelSpace A] [StandardBorelSpace A] in
private theorem chart_of_digit {b : ℝ} (hb : 2 < b)
    {f : (ℕ → Bool) → ℝ} (hf : Measurable f) (hbound : ∀ x, |f x| ≤ 1)
    (hinj : Function.Injective f)
    (htail : ∀ x y : ℕ → Bool, x 0 = y 0 →
      dist (f (fun n => x (n+1))) (f (fun n => y (n+1))) ≤ b * dist (f x) (f y))
    (hlip : ∀ x y, dist (f x) (f y) ≤ dist x y) :
    ∃ G : TransverseChart μ (system A Bool) (L 2) (L 1) 1,
      G.Adapted ∧ (∫ x, G.φ x ∂μ) = Real.log b := by
  let π := fun x : Space A × Space Bool => fun _ : Fin 1 => f x.2.1
  have hp : Measurable π := Measurable.of_eval fun _ => hf.comp measurable_snd.fst
  refine ⟨⟨π, hp, ?_, univ, ae_of_all _ (fun _ => mem_univ _), ?_, fun _ => Real.log b,
    fun _ => 0, integrable_const _, integrable_const _, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro x
    simpa only [π, pi_norm_const, Real.norm_eq_abs] using hbound x.2.1
  · intro x _ y _ he hp'
    exact (labels H x y).2.mpr ⟨he, Prod.ext (hinj (congrFun hp' 0)) (slow_past H x y he)⟩
  · intro x _ y _ he _
    have hxy := ((H.step 2 (by decide) le_rfl _ _).mp he).2
    simp only [π, dist_pi_const, Real.exp_log (by linarith : 0 < b)]
    exact htail _ _ (current H x y hxy).1
  · intro x y he
    change π x = π y
    unfold π
    rw [((labels H x y).2.mp he).2]
  · refine ae_of_all μ fun x => ⟨1, one_pos, fun y _ => ?_⟩
    change dist (π y) (π x) ≤ 1 * dist y x
    simp only [π, dist_pi_const, one_mul, Prod.dist_eq]
    exact (hlip _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  · simp

omit [Fintype A] [BorelSpace A] [StandardBorelSpace A] in
/-- For every slope above log 2, a base between 2 and its exponential
gives an adapted coordinate with a strictly smaller log expansion. -/
theorem binary_adapted :
    AdaptedBound μ (system A Bool) (L 2) (L 1) 1 (Real.log 2) := by
  intro r hr
  obtain ⟨b, hb, hbr⟩ := exists_between ((Real.log_lt_iff_lt_exp (by norm_num)).mp hr)
  obtain ⟨_, hf, hbound, hinj, htail, hlip⟩ := binary_coordinate_lipschitz hb
  obtain ⟨G, had, hG⟩ := chart_of_digit H hb hf hbound hinj htail hlip
  exact ⟨G, had, hG.trans_lt ((Real.log_lt_iff_lt_exp (by linarith)).mpr hbr)⟩

omit [Fintype A] [BorelSpace A] [StandardBorelSpace A] in
/-- The adapted coordinate also controls the entropy increment. -/
theorem binary_chart :
    TransverseBound μ (system A Bool) (L 2) (L 1) 1 (Real.log 2) :=
  (binary_adapted H).bound

/-- The extra entropy after the fast level is at most log 2 for every
ergodic joining with a binary slow shift, including dependent joinings. -/
theorem binary_gap (ht : Ergodic (system A Bool) μ) :
    0 ≤ flagEntropy μ (system A Bool) L 2 - flagEntropy μ (system A Bool) L 1 ∧
    flagEntropy μ (system A Bool) L 2 - flagEntropy μ (system A Bool) L 1 ≤ Real.log 2 := by
  simpa using H.transverse_entropy ht (i := 1) le_rfl (by decide)
    (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)) (binary_chart H)

omit H in
/-- Both partial entropies, the exact fast dimension and the gap bound
follow from the invariant ergodic joining alone. -/
theorem binary_shift_square (ht : Ergodic (system A Bool) μ) :
    ∃ k : ℕ, ∃ a : Space A × Space Bool → Fin k → Bool, ∃ L : ℕ → Label (Space A × Space Bool),
      Tower μ (system A Bool) (1/32) (1/32) rates 2 a L ∧
      ∃ h₁ h₂ : ℝ, ObservationData μ (system A Bool) (L 1) h₁ ∧
        ObservationData μ (system A Bool) (L 2) h₂ ∧
        (h₂ : EReal) = ksEntropy μ (system A Bool) ∧
        (∀ᵐ x ∂μ, Exact ((L 1).law μ x) (h₁ / Real.log 4)) ∧
        0 ≤ h₂ - h₁ ∧ h₂ - h₁ ≤ Real.log 2 := by
  obtain ⟨k, a, L, H, _, h₁, h₂, ho, ho', he, hd⟩ := shift_square ht
  have h := binary_gap H ht
  rw [H.flag_entropy_eq ht.measurable (show 1 ≤ 2 by decide) le_rfl,
    H.flag_entropy_eq ht.measurable (i := 1) le_rfl (by decide),
    IsLUB.unique (H.observation ht.measurable 2 (by decide) le_rfl).step ho'.step,
    IsLUB.unique (H.observation ht.measurable 1 le_rfl (by decide)).step ho.step] at h
  exact ⟨k, a, L, H, h₁, h₂, ho, ho', he, hd, h⟩

end LedrappierYoung.Fast.ShiftExample
