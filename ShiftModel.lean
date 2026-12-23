module

public import SmoothDynamics.Subordinate
public import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Tactic.Linarith

/-!
# The two-sided full shift at two speeds

We write the future, including the present, and the reversed strict past as
a pair of one-sided streams with Mathlib's dyadic prefix metric. The shift
and its square satisfy the two different metric hypotheses in the product
theorem. All assertions allow finite alphabets of arbitrary cardinality.
-/

@[expose] public section

open SmoothDynamics.Subordinate MeasureTheory
namespace InvariantGraphs.ShiftModel

attribute [local instance] PiNat.metricSpace

abbrev Stream (A : Type) := ℕ → A
abbrev Space (A : Type) := Stream A × Stream A

variable {A : Type}

def headAdd (a : A) (x : Stream A) : Stream A
  | 0 => a
  | n+1 => x n

def tail (x : Stream A) (n : ℕ) := x (n+1)

/-- Move the present symbol into the past, shifting all other indices by one. -/
def shift (A : Type) : Space A ≃ Space A where
  toFun z := (tail z.1, headAdd (z.1 0) z.2)
  invFun z := (headAdd (z.2 0) z.1, tail z.2)
  left_inv := by
    intro z
    apply Prod.ext
    · funext n
      cases n <;> rfl
    · rfl
  right_inv := by
    intro z
    apply Prod.ext
    · rfl
    · funext n
      cases n <;> rfl

/-- Two full shift steps per unit time. -/
def square (A : Type) : Space A ≃ Space A := (shift A).trans (shift A)

variable [TopologicalSpace A] [DiscreteTopology A]

private theorem headAdd_dist (a : A) (x y : Stream A) :
    dist (headAdd a x) (headAdd a y) ≤ (1 / 2 : ℝ) * dist x y := by
  rcases eq_or_ne x y with rfl | he
  · simp
  rw [PiNat.dist_eq_of_ne he, ← pow_succ', ← PiNat.mem_cylinder_iff_dist_le]
  apply PiNat.mem_cylinder_iff.mpr
  intro i hi
  cases i with
  | zero => rfl
  | succ i =>
    change x i = y i
    exact PiNat.apply_eq_of_lt_firstDiff (Nat.lt_of_succ_lt_succ hi)

private theorem tail_dist (x y : Stream A) :
    (1 / 2 : ℝ) * dist (tail x) (tail y) ≤ dist x y := by
  rcases eq_or_ne x y with rfl | he
  · simp
  rw [PiNat.dist_eq_of_ne he]
  generalize hd : PiNat.firstDiff x y = n
  cases n with
  | zero =>
    rw [pow_zero]
    linarith [PiNat.dist_le_one (tail x) (tail y)]
  | succ n =>
    rw [pow_succ']
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply PiNat.mem_cylinder_iff_dist_le.mp
    apply PiNat.mem_cylinder_iff.mpr
    intro i hi
    change x (i+1) = y (i+1)
    exact PiNat.apply_eq_of_lt_firstDiff (by rw [hd]; exact Nat.succ_lt_succ hi)

private theorem head_eq {x y : Stream A} (h : dist x y < 1) : x 0 = y 0 :=
  PiNat.apply_eq_of_dist_lt (n := 0) (by simpa only [pow_zero] using h) le_rfl

theorem shift_forward (x y : Space A) :
    (1 / 2 : ℝ) * dist (shift A x) (shift A y) ≤ dist x y := by
  change (1 / 2 : ℝ) * dist (tail x.1, headAdd (x.1 0) x.2)
    (tail y.1, headAdd (y.1 0) y.2) ≤ dist x y
  rw [Prod.dist_eq, Prod.dist_eq, mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2)]
  refine max_le ((tail_dist _ _).trans (le_max_left _ _)) ?_
  by_cases he : dist x.1 y.1 < 1
  · rw [head_eq he]
    apply le_trans _ (le_max_right _ _)
    linarith [headAdd_dist (y.1 0) x.2 y.2, dist_nonneg (x := x.2) (y := y.2)]
  · apply le_trans _ (le_max_left _ _)
    linarith [PiNat.dist_le_one (headAdd (x.1 0) x.2) (headAdd (y.1 0) y.2)]

theorem square_forward (x y : Space A) :
    (1 / 4 : ℝ) * dist (square A x) (square A y) ≤ dist x y := by
  change (1 / 4 : ℝ) * dist (shift A (shift A x)) (shift A (shift A y)) ≤ dist x y
  linarith [shift_forward x y, shift_forward (shift A x) (shift A y)]

omit [TopologicalSpace A] [DiscreteTopology A] in
private theorem past_coordinate (z : Space A) (n i : ℕ) :
    (((shift A).symm^[n] z).2 i) = z.2 (i + n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change (((shift A).symm^[n] z).2 (i + 1)) = _
    rw [ih, show i + 1 + n = i + (n+1) by omega]

private theorem backward_bound {x y : Space A} (h : x.2 = y.2) :
    dist ((shift A).symm x) ((shift A).symm y) ≤ dist x y * (1 / 2 : ℝ) := by
  change dist (headAdd (x.2 0) x.1, tail x.2)
    (headAdd (y.2 0) y.1, tail y.2) ≤ dist x y * (1 / 2 : ℝ)
  rw [Prod.dist_eq, Prod.dist_eq, h, dist_self, dist_self, max_eq_left dist_nonneg,
      max_eq_left dist_nonneg, mul_comm]
  exact headAdd_dist _ _ _

/-- Backward closeness at all times forces equality of the entire strict past. -/
theorem shift_contracts (A : Type) [TopologicalSpace A] [DiscreteTopology A] :
    ContractsPast (shift A) 1 (1 / 2) := by
  intro x y hd
  have h : x.2 = y.2 := by
    funext n
    have hn := hd n
    rw [Prod.dist_eq, max_lt_iff] at hn
    simpa only [past_coordinate, zero_add] using head_eq hn.2
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have he : ((shift A).symm^[n] x).2 = ((shift A).symm^[n] y).2 := by
      funext i
      rw [past_coordinate, past_coordinate, h]
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ, ← mul_assoc]
    exact (backward_bound he).trans (mul_le_mul_of_nonneg_right ih (by norm_num))

/-- At even times, a slightly smaller scale controls intermediate odd times by the
forward Lipschitz bound. The backward rate is then one quarter per two steps. -/
theorem square_contracts (A : Type) [TopologicalSpace A] [DiscreteTopology A] :
    ContractsPast (square A) (1 / 2) (1 / 4) := by
  intro x y hd
  have even (n : ℕ) : dist ((shift A).symm^[2*n] x) ((shift A).symm^[2*n] y) < 1/2 := by
    rw [Function.iterate_mul]
    exact hd n
  have hall (n : ℕ) : dist ((shift A).symm^[n] x) ((shift A).symm^[n] y) < 1 := by
    obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' n
    · rw [hk]
      linarith [even k]
    · have hn := even (k+1)
      rw [show 2*(k+1) = n+1 by omega,
        Function.iterate_succ_apply', Function.iterate_succ_apply'] at hn
      have h := (shift_forward _ _).trans_lt hn
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
      linarith
  intro n
  have h := shift_contracts A x y hall (2*n)
  rw [Function.iterate_mul, pow_mul, show ((1/2 : ℝ)^2) = 1/4 by norm_num] at h
  exact h

end InvariantGraphs.ShiftModel
