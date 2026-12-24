import LedrappierYoung.LeafCoordinates
import LedrappierYoung.BinaryCoordinate
import LedrappierYoung.FastExample

/-!
# Transverse coordinates directly from the past of two binary shifts

A common past with mesh below one half fixes both strict pasts. A common
past one time step later therefore fixes two fast digits and one slow digit.
The real coordinates below read the corresponding futures without needing
a measurable code for either leaf relation.
-/

open MeasureTheory InvariantGraphs.ShiftModel SmoothDynamics.Subordinate Set

namespace LedrappierYoung.Fast.ShiftExample

attribute [local instance] PiNat.metricSpace

abbrev BinaryPair := Space Bool × Space Bool
abbrev doubleShift := system Bool Bool

/-- The fine relation fixes the entire slow sequence in addition to the common past. -/
def pairFine {I : Type} (a : BinaryPair → I) (x y : BinaryPair) : Prop :=
  past doubleShift a x = past doubleShift a y ∧ x.2 = y.2

variable {I : Type} {a : BinaryPair → I}

/-- The mesh sees the two most recent fast symbols and the most recent slow
symbol. Repeating the test backwards recovers both complete strict pasts. -/
theorem strict_pasts_of_close {x y : BinaryPair}
    (h : ∀ n : ℕ, dist (doubleShift.symm^[n] x) (doubleShift.symm^[n] y) < 1/2) :
    x.1.2 = y.1.2 ∧ x.2.2 = y.2.2 := by
  have back {z w : BinaryPair}
      (he : ∀ n : ℕ, dist (doubleShift.symm^[n] z) (doubleShift.symm^[n] w) < 1/2) :
      ∀ n : ℕ, dist (doubleShift.symm^[n] (doubleShift.symm z))
        (doubleShift.symm^[n] (doubleShift.symm w)) < 1/2 := fun n => he (n+1)
  have digits {z w : BinaryPair}
      (he : ∀ n : ℕ, dist (doubleShift.symm^[n] z) (doubleShift.symm^[n] w) < 1/2) :
      (∀ i ≤ 1, z.1.2 i = w.1.2 i) ∧ z.2.2 0 = w.2.2 0 := by
    have hd : dist z w < 1 / 2 := he 0
    simp only [Prod.dist_eq, max_lt_iff] at hd
    exact ⟨fun _ hi => PiNat.apply_eq_of_dist_lt (n := 1) (by simpa only [pow_one] using hd.1.2) hi,
      PiNat.apply_eq_of_dist_lt (n := 0) (hd.2.2.trans (by norm_num)) le_rfl⟩
  constructor
  · funext n
    induction n using Nat.twoStepInduction generalizing x y with
    | zero => exact (digits h).1 0 (by decide)
    | one => exact (digits h).1 1 le_rfl
    | more n ih _ => exact ih (back h)
  · funext n
    induction n generalizing x y with
    | zero => exact (digits h).2
    | succ n ih => exact ih (back h)

theorem strict_pasts (hf : ∀ x y, a x = a y → dist x y < 1/2) {x y : BinaryPair}
    (h : past doubleShift a x = past doubleShift a y) :
    x.1.2 = y.1.2 ∧ x.2.2 = y.2.2 :=
  strict_pasts_of_close fun n => hf _ _ (congrFun h n)

variable {μ : Measure BinaryPair} [IsProbabilityMeasure μ]

/-- A scalar coordinate with a constant expansion bound gives a chart in
dimension one with Hölder exponent one on the whole space. -/
private theorem scalar_digits {coarse fine : BinaryPair → BinaryPair → Prop} {χ : ℝ}
    (h : ∀ r > χ, ∃ (q : BinaryPair → ℝ) (d : ℝ), d < r ∧ Measurable q ∧
      (∀ x, |q x| ≤ 1) ∧ (∀ x y, fine x y → q x = q y) ∧
      (∀ x y, coarse x y → q x = q y → fine x y) ∧
      (∀ x y, coarse (doubleShift x) (doubleShift y) →
        dist (q (doubleShift x)) (q (doubleShift y)) ≤ Real.exp d * dist (q x) (q y)) ∧
      ∀ x y, dist (q x) (q y) ≤ dist x y) :
    Recurrent.LeafCoordinates μ doubleShift univ coarse fine 1 χ := by
  intro r hr
  obtain ⟨q, d, hd, hm, hb, hc, hs, he, hl⟩ := h r hr
  let G : Recurrent.LeafChart μ doubleShift univ coarse fine 1 := {
    π := fun x _ => q x
    measurable := Measurable.of_eval fun _ => hm
    bounded := fun x => by simpa only [pi_norm_const, Real.norm_eq_abs] using hb x
    constant := fun x _ y _ hxy => funext fun _ => hc x y hxy
    domain := univ
    subset := subset_rfl
    full := ae_of_all _ fun _ => mem_univ _
    separates := fun x _ y _ hxy hp => hs x y hxy (congrFun hp 0)
    φ := fun _ => d
    ψ := fun _ => 0
    expansion := integrable_const _
    radius := integrable_const _
    estimate := fun x _ y _ hxy _ => by simpa only [dist_pi_const] using he x y hxy }
  refine ⟨G, 1, fun _ => univ, one_pos, le_rfl, ?_, fun _ => MeasurableSet.univ, ?_⟩
  · simpa [G] using hd
  · refine ae_of_all _ fun x => ⟨0, mem_univ _, 1, one_pos, fun y _ _ _ => ?_⟩
    simpa only [G, dist_pi_const, Real.rpow_one, one_mul] using hl y x

/-- Within the fine relation the fast future separates points. Deleting
two common digits costs a factor `b²` for any base `b > 2`. -/
theorem first_digits (hf : ∀ x y, a x = a y → dist x y < 1/2) :
    Recurrent.LeafCoordinates μ doubleShift univ (pairFine a) Eq 1 (Real.log 4) := by
  apply scalar_digits
  intro r hr
  have hlog : Real.log 4 = Real.log 2 + Real.log 2 := by
    rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  have hl : Real.log 2 < r / 2 := by linarith
  obtain ⟨b, hb, hbr⟩ := exists_between ((Real.log_lt_iff_lt_exp (by norm_num)).mp hl)
  have hb₀ : 0 < b := by linarith
  have hblog := (Real.log_lt_iff_lt_exp hb₀).mpr hbr
  obtain ⟨f, hm, hw, hi, ht, hLip⟩ := binary_coordinate_lipschitz hb
  refine ⟨fun x => f x.1.1, Real.log b + Real.log b, by linarith, hm.comp measurable_fst.fst,
    fun x => hw _, ?_, ?_, ?_, ?_⟩
  · rintro x _ rfl
    rfl
  · intro x y h he
    exact Prod.ext (Prod.ext (hi he) (strict_pasts hf h.1).1) h.2
  · intro x y h
    have hp := (strict_pasts hf h.1).1
    have h₀ := ht x.1.1 y.1.1 (congrFun hp 1)
    have h₁ := ht (tail x.1.1) (tail y.1.1) (congrFun hp 0)
    rw [Real.exp_add, Real.exp_log hb₀, mul_assoc]
    exact h₁.trans (mul_le_mul_of_nonneg_left h₀ hb₀.le)
  · intro x y
    simp only [Prod.dist_eq]
    exact (hLip _ _).trans ((le_max_left _ _).trans (le_max_left _ _))

/-- Within a common past the slow future determines the fine class.
Deleting one common digit costs a factor `b` for any base `b > 2`. -/
theorem second_digits (hf : ∀ x y, a x = a y → dist x y < 1/2) :
    Recurrent.LeafCoordinates μ doubleShift univ
      (fun x y => past doubleShift a x = past doubleShift a y) (pairFine a) 1 (Real.log 2) := by
  apply scalar_digits
  intro r hr
  obtain ⟨b, hb, hbr⟩ := exists_between ((Real.log_lt_iff_lt_exp (by norm_num)).mp hr)
  have hb₀ : 0 < b := by linarith
  obtain ⟨f, hm, hw, hi, ht, hLip⟩ := binary_coordinate_lipschitz hb
  refine ⟨fun x => f x.2.1, Real.log b, (Real.log_lt_iff_lt_exp hb₀).mpr hbr,
    hm.comp measurable_snd.fst, fun x => hw _, ?_, ?_, ?_, ?_⟩
  · intro x y h
    exact congrArg (fun z : Space Bool => f z.1) h.2
  · intro x y h he
    exact ⟨h, Prod.ext (hi he) (strict_pasts hf h).2⟩
  · intro x y h
    rw [Real.exp_log hb₀]
    exact ht x.2.1 y.2.1 (congrFun (strict_pasts hf h).2 0)
  · intro x y
    simp only [Prod.dist_eq]
    exact (hLip _ _).trans ((le_max_left _ _).trans (le_max_right _ _))

end LedrappierYoung.Fast.ShiftExample
