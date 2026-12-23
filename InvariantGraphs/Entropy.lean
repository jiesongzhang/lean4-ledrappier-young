module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Lemma 3.1. Comparing partial entropies

The input consists of one-step chain rule estimates for finite names, the
martingale limit for a generating partition, and the finite-coarsening definition
of entropy. We prove the cap on the number of likely labels and the vanishing
exceptional probability without assuming integrability of the information.
-/

open Filter MeasureTheory
open scoped Topology

namespace InvariantGraphs

/-- Every finite collection of labels of mass at least 1/(k+1) has at most
k+1 members. This formulation allows arbitrary, even uncountable, label types. -/
def HeavyLabelCap {Y : Type} (p : Y → ℝ) (k : ℕ) : Prop :=
  ∀ S : Finset Y, (∀ y ∈ S, 1 / ((k : ℝ) + 1) ≤ p y) → S.card ≤ k + 1

theorem heavyLabelCap_of_mass {Y : Type} {p : Y → ℝ}
    (hp : ∀ S : Finset Y, ∑ y ∈ S, p y ≤ 1) (k : ℕ) :
    HeavyLabelCap p k := by
  intro S hS
  have h : (S.card : ℝ) / ((k : ℝ) + 1) ≤ 1 := calc
    _ = ∑ _y ∈ S, 1 / ((k : ℝ) + 1) := by simp [div_eq_mul_inv]
    _ ≤ ∑ y ∈ S, p y := Finset.sum_le_sum hS
    _ ≤ 1 := hp S
  have h' := (div_le_iff₀ (by positivity : 0 < (k : ℝ) + 1)).mp h
  rw [one_mul] at h'
  exact_mod_cast h'

/-- Continuity from above at the null set where the observed mass is not positive. -/
theorem smallMass_tendsto_zero {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {p : Ω → ℝ}
    (hmeas : Measurable p) (hpos : ∀ᵐ x ∂μ, 0 < p x) :
    Tendsto (fun k : ℕ => μ.real {x | p x < 1 / ((k : ℝ) + 1)}) atTop (𝓝 0) := by
  let E : ℕ → Set Ω := fun k => {x | p x < 1 / ((k : ℝ) + 1)}
  have hm : ∀ k, NullMeasurableSet (E k) μ := fun _ =>
    (measurableSet_lt hmeas measurable_const).nullMeasurableSet
  have hanti : Antitone E := by
    intro i j hij x hx
    exact lt_of_lt_of_le hx (one_div_le_one_div_of_le (by positivity)
      (add_le_add (Nat.cast_le.mpr hij : (i : ℝ) ≤ (j : ℝ)) (le_refl (1 : ℝ))))
  have hnull : μ (⋂ k, E k) = 0 := by
    apply measure_mono_null _ (ae_iff.mp hpos)
    intro x hx hpx
    obtain ⟨k, hk⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds hpx)).exists
    exact (lt_asymm (Set.mem_iInter.mp hx k)) hk
  have ht := tendsto_measure_iInter_atTop hm hanti ⟨0, measure_ne_top μ _⟩
  rw [hnull] at ht
  simpa only [Function.comp_def, ENNReal.toReal_zero, Measure.real, E] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht

/-- The law of the observed B-label conditional on the A-label.
The function mass x y represents the mass of the singleton label y, allowing
a diffuse part. Only the observed singleton mass needs to be measurable. -/
structure LabelExperiment {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) where
  Y : Type
  label : Ω → Y
  mass : Ω → Y → ℝ
  subprob : ∀ᵐ x ∂μ, ∀ S : Finset Y, ∑ y ∈ S, mass x y ≤ 1
  measurable : Measurable (fun x => mass x (label x))


variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

namespace LabelExperiment

/-- Observed label mass. -/
def observed (e : LabelExperiment μ) (x : Ω) := e.mass x (e.label x)

/-- The exceptional probability for the threshold K = k + 1. -/
noncomputable def bad (e : LabelExperiment μ) (k : ℕ) : ℝ :=
  μ.real {x | e.mass x (e.label x) < 1 / ((k : ℝ) + 1)}

def cap (e : LabelExperiment μ) (k : ℕ) : Prop :=
  ∀ᵐ x ∂μ, HeavyLabelCap (e.mass x) k

theorem cap_holds (e : LabelExperiment μ) (k : ℕ) : e.cap k := by
  exact e.subprob.mono fun _ hx => heavyLabelCap_of_mass hx k

theorem bad_tendsto_zero [IsFiniteMeasure μ] (e : LabelExperiment μ)
    (hp : ∀ᵐ x ∂μ, 0 < e.observed x) : Tendsto e.bad atTop (𝓝 0) := by
  exact smallMass_tendsto_zero e.measurable hp

end LabelExperiment

/-- Finite chain rule inputs for splitting a name according to an event.
The good and bad costs include the probabilities of their respective events.
The label is recorded on the good event only, and the event itself is determined
by the joint labels. -/
structure NameSplit (a b : ℝ) (e : LabelExperiment μ) (k n alphabet : ℕ) where
  flagCost : ℝ
  goodCost : ℝ
  badCost : ℝ
  labelCost : ℝ
  jointGood : ℝ
  joint : ℝ
  recordEvent : a ≤ flagCost + goodCost + badCost
  binary : flagCost ≤ Real.log 2
  recordLabel : goodCost ≤ labelCost + jointGood
  labelBound : e.cap k → labelCost ≤ Real.log ((k : ℝ) + 1)
  good_le_joint : jointGood ≤ joint
  conditioning : joint ≤ b
  nameBound : badCost ≤ (n : ℝ) * (e.bad k * Real.log alphabet)

/-- The comparison of finite-name costs after recording one bit and a likely label. -/
theorem NameSplit.bound {a b : ℝ} {e : LabelExperiment μ} {k n alphabet : ℕ}
    (D : NameSplit a b e k n alphabet) :
    a ≤ Real.log 2 + Real.log ((k : ℝ) + 1) + b +
      (n : ℝ) * (e.bad k * Real.log alphabet) := by
  linarith only [D.recordEvent, D.binary, D.recordLabel, D.labelBound (e.cap_holds k),
    D.good_le_joint, D.conditioning, D.nameBound]

/-- Analytic inputs for the two increasing generators of Lemma 3.1.
Part indexes finite coarsenings of the one-step refinement of A.
The one-letter entropy given A is letter P, and that given the s-step refinement
of B is residual P s. The two chain rules appear in nextA and in revealB with
its individual letter estimates. -/
structure EntropyInputs (μ : Measure Ω) (hA hB : ℝ) where
  exp : LabelExperiment μ
  Part : Type
  alphabet : Part → ℕ
  letter : Part → ℝ
  coarsenings : IsLUB (Set.range letter) hA
  namesA : Part → ℕ → ℝ
  namesB : Part → ℕ → ℝ
  emptyA : ∀ P, 0 ≤ namesA P 0
  nextA : ∀ P n, namesA P n + letter P ≤ namesA P (n + 1)
  split : ∀ P k n, NameSplit (namesA P n) (namesB P n) exp k n (alphabet P)
  residual : Part → ℕ → ℝ
  generated : ∀ P, Tendsto (residual P) atTop (𝓝 0)
  remaining : Part → ℕ → ℕ → ℕ → ℝ
  revealB : ∀ P (s n : ℕ), namesB P n ≤ ((n : ℝ) + (s : ℝ)) * hB +
    ∑ j ∈ Finset.range n, remaining P s n j
  eachLetter : ∀ P s n j, j < n → remaining P s n j ≤ residual P s

/-- A fixed cost independent of name length disappears in the entropy rate. -/
theorem rate_le_of_bounded_cost {u v C : ℝ}
    (h : ∀ n : ℕ, (n : ℝ) * u ≤ (n : ℝ) * v + C) : u ≤ v := by
  have ht : Tendsto (fun n : ℕ => v + C / (n : ℝ)) atTop (𝓝 v) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := v)).add (tendsto_const_div_atTop_nhds_zero_nat C)
  apply ge_of_tendsto ht
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have h' : u - v ≤ C / (n : ℝ) := (le_div_iff₀ hn').mpr (by linarith only [h n])
  linarith only [h']

namespace EntropyInputs

variable {hA hB : ℝ} (D : EntropyInputs μ hA hB)

/-- Equation (3.2) for the finite partition P. -/
theorem lowerA (P : D.Part) (n : ℕ) : (n : ℝ) * D.letter P ≤ D.namesA P n := by
  induction n with
  | zero => simpa using D.emptyA P
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul]
    exact (add_le_add ih (le_refl _)).trans (D.nextA P n)

/-- The uncertainty after first revealing the longer name of B. -/
theorem upperB (P : D.Part) (s n : ℕ) :
    D.namesB P n ≤ ((n : ℝ) + (s : ℝ)) * hB + (n : ℝ) * D.residual P s := by
  refine (D.revealB P s n).trans (add_le_add (le_refl _) ?_)
  have hsum : (∑ j ∈ Finset.range n, D.remaining P s n j) ≤
      ∑ _j ∈ Finset.range n, D.residual P s :=
    Finset.sum_le_sum fun j hj => D.eachLetter P s n j (Finset.mem_range.mp hj)
  simpa using hsum

/-- First let the name length tend to infinity, keeping both cutoffs fixed. -/
theorem fixedCutoffs (P : D.Part) (s k : ℕ) :
    D.letter P ≤ hB + D.residual P s + D.exp.bad k * Real.log (D.alphabet P) := by
  apply rate_le_of_bounded_cost (C := Real.log 2 + Real.log ((k : ℝ) + 1) + (s : ℝ) * hB)
  intro n
  linarith only [D.lowerA P n, (D.split P k n).bound, D.upperB P s n]

/-- The remaining uncertainty vanishes by generation and positivity of the
observed label mass. No uniformity in the choice of P is required. -/
theorem letter_le [IsFiniteMeasure μ] (hp : ∀ᵐ x ∂μ, 0 < D.exp.observed x) (P : D.Part) : D.letter P ≤ hB := by
  have htail := (D.exp.bad_tendsto_zero hp).mul_const (Real.log (D.alphabet P))
  have ht := ((tendsto_const_nhds (x := hB)).add (D.generated P)).add htail
  rw [zero_mul, add_zero, add_zero] at ht
  exact ge_of_tendsto' ht fun k => D.fixedCutoffs P k k

end EntropyInputs

/-- Lemma 3.1 from the standard entropy inputs and positivity (3.1). -/
theorem lemma_3_1 [IsFiniteMeasure μ] {hA hB : ℝ} (D : EntropyInputs μ hA hB)
    (hp : ∀ᵐ x ∂μ, 0 < D.exp.observed x) : hA ≤ hB := by
  apply D.coarsenings.2
  rintro _ ⟨P, rfl⟩
  exact D.letter_le hp P

end InvariantGraphs
