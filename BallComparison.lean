module

public import SmoothDynamics

/-!
# Geometric comparison of past atoms and metric balls at a single expansion rate

Forward distortion controls the new symbols, while contraction through the
whole past bounds the diameter of each refined atom. Only the inner inclusion
needs to be restricted to the initial atom.
-/

@[expose] public section

open Metric SmoothDynamics.Subordinate

namespace InvariantGraphs.SingleRate

variable {X Y : Type*} [MetricSpace X] {T : X ≃ X} {a : X → Y} {x : X}
  {ρ ε δ : ℝ} {w : ℕ → ℝ}

/-- A lower bound on inverse distortion gives a uniform bound at every forward time. -/
private theorem forward_bound (hρ : 0 < ρ)
    (hT : ∀ x y, ρ * dist (T x) (T y) ≤ dist x y) (x y : X) (n : ℕ) :
    dist (T^[n] x) (T^[n] y) * ρ ^ n ≤ dist x y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ',
      ← mul_assoc, mul_comm _ ρ]
    exact (mul_le_mul_of_nonneg_right (hT _ _) (pow_nonneg hρ.le _)).trans ih

/-- A forward orbit with clearance `δ * w n` from the symbol boundaries gives
an inner ball relative to the initial past atom and an ambient outer ball.
Neither measurability nor a particular decay law for the weights is required. -/
theorem inclusions (hρ : 0 < ρ) (hlt : ρ < 1)
    (hT : ∀ x y, ρ * dist (T x) (T y) ≤ dist x y)
    (hc : ContractsPast T ε ρ) (hf : ∀ x y, a x = a y → dist x y < ε)
    (hw : ∀ n, 0 < w n) (hw' : Antitone w)
    (hδ : 0 < δ ∧ ∀ (n : ℕ) (y : X),
      dist (T^[n] x) y < δ * w n → a (T^[n] x) = a y) (n : ℕ) :
    ball x ((min δ ε * w n) * ρ^n) ∩ {y | past T a y = past T a x} ⊆
      {y | past T a (T^[n] y) = past T a (T^[n] x)} ∧
    {y | past T a (T^[n] y) = past T a (T^[n] x)} ⊆ ball x (ε * ρ^n) := by
  constructor
  · have hε : 0 < ε := by simpa using hf x x rfl
    have hm := lt_min hδ.1 hε
    induction n with
    | zero => exact fun _ hy => hy.2
    | succ n ih =>
      rintro y ⟨hy, ha⟩
      have hsmall : min δ ε * w (n+1) * ρ^(n+1) ≤ min δ ε * w n * ρ^n := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left (hw' (Nat.le_succ n)) hm.le)
          _ (pow_nonneg hρ.le _) (mul_pos hm (hw n)).le
        rw [pow_succ]
        exact mul_le_of_le_one_right (pow_nonneg hρ.le _) hlt.le
      have hprev := ih ⟨ball_subset_ball hsmall hy, ha⟩
      have hdist : dist (T^[n+1] x) (T^[n+1] y) < δ * w (n+1) := by
        apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right (min_le_left δ ε) (hw _).le)
        apply lt_of_mul_lt_mul_right _ (pow_nonneg hρ.le (n+1))
        apply (forward_bound hρ hT x y (n+1)).trans_lt
        rw [dist_comm]
        exact mem_ball.mp hy
      apply funext
      rintro (_ | k)
      · exact (hδ.2 (n+1) _ hdist).symm
      · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', past_succ, past_succ]
        exact congrFun hprev k
  · intro y hy
    obtain ⟨hcon, hball⟩ := atom_subset_plaque hc hf (T^[n] x) hy
    have hd := hcon n
    have hi : Function.LeftInverse T.symm T := T.symm_apply_apply
    rw [hi.iterate n x, hi.iterate n y] at hd
    apply mem_ball.mpr
    rw [dist_comm]
    refine hd.trans_lt (mul_lt_mul_of_pos_right ?_ (pow_pos hρ _))
    rw [dist_comm]
    exact mem_ball.mp hball

end InvariantGraphs.SingleRate
