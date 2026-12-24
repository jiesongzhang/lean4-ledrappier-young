import LedrappierYoung.LinearWindow
import Mathlib.LinearAlgebra.Projection

/-!
# A hyperbolic splitting rules out bounded trajectories

Uniform contraction and expansion for one common iterate suffice.
No regularity of the splitting or uniform bound for its projections
is used. The base need not carry a topology.
-/

open Filter
open scoped Topology

namespace LedrappierYoung

variable {X V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Apply the generators at the first `n` points of the backward orbit. -/
noncomputable def linearSegment (T : X ≃ X) (G : X → V →L[ℝ] V) (x : X) :
    ℕ → V → V
  | 0 => id
  | n + 1 => fun v => G (T.symm^[n] x) (linearSegment T G x n v)

/-- The backward generator preserves the splitting, contracting `E` and
expanding `F` over a fixed positive number of steps. -/
structure HyperbolicPair (T : X ≃ X) (G : X → V →L[ℝ] V) (E F : X → Submodule ℝ V) : Prop where
  split : ∀ x, IsCompl (E x) (F x)
  left : ∀ x, ∀ e ∈ E x, G x e ∈ E (T.symm x)
  right : ∀ x, ∀ f ∈ F x, G x f ∈ F (T.symm x)
  gap : ∃ (N : ℕ) (a : ℝ), 0 < N ∧ 0 ≤ a ∧ a < 1 ∧
    (∀ x, ∀ e ∈ E x, ‖linearSegment T G x N e‖ ≤ a * ‖e‖) ∧
    (∀ x, ∀ f ∈ F x, ‖f‖ ≤ a * ‖linearSegment T G x N f‖)

variable {T : X ≃ X} {G : X → V →L[ℝ] V} {E F : X → Submodule ℝ V}

/-- A solution of the recurrence realizes the finite products on each
segment of its trajectory. -/
theorem linearSegment_eq {z : ℤ → X} {v : ℤ → V}
    (hz : ∀ i, z (i + 1) = T.symm (z i)) (hv : ∀ i, v (i + 1) = G (z i) (v i))
    (i : ℤ) (n : ℕ) : linearSegment T G (z i) n (v i) = v (i + n) := by
  have orbit (k : ℕ) : T.symm^[k] (z i) = z (i + k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, Int.natCast_succ, ← add_assoc, hz]
  induction n with
  | zero => simp [linearSegment]
  | succ n ih =>
    simp only [linearSegment, orbit, ih, Int.natCast_succ, ← add_assoc, hv]

namespace HyperbolicPair

/-- Uniform estimates with any common decay sequence suffice. For instance
one may take `r n = C * a ^ n` for `0 ≤ a < 1`. -/
theorem of_decay {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (hr₀ : ∀ n, 0 ≤ r n)
    (hs : ∀ x, IsCompl (E x) (F x))
    (hl : ∀ x, ∀ e ∈ E x, G x e ∈ E (T.symm x))
    (hf : ∀ x, ∀ f ∈ F x, G x f ∈ F (T.symm x))
    (he : ∀ n x, ∀ e ∈ E x, ‖linearSegment T G x n e‖ ≤ r n * ‖e‖)
    (hu : ∀ n x, ∀ f ∈ F x, ‖f‖ ≤ r n * ‖linearSegment T G x n f‖) :
    HyperbolicPair T G E F := by
  obtain ⟨n, hn, hlt⟩ := ((eventually_gt_atTop 0).and
    (hr.eventually_lt_const zero_lt_one)).exists
  exact ⟨hs, hl, hf, n, r n, hn, hr₀ n, hlt, he n, hu n⟩

omit [NormedSpace ℝ V] in
private theorem zero_of_bounded {a C : ℝ} (ha : 0 ≤ a) (hlt : a < 1)
    {u : ℤ → V} (d i : ℤ) (he : ∀ j, ‖u j‖ ≤ a * ‖u (j + d)‖)
    (hb : ∀ n : ℕ, ‖u (i + n * d)‖ ≤ C) : u i = 0 := by
  have hlim : Tendsto (fun n : ℕ => a ^ n * C) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ha hlt).mul_const C
  apply norm_le_zero_iff.mp
  apply ge_of_tendsto hlim
  refine .of_forall fun n => ?_
  have hpow : ‖u i‖ ≤ a ^ n * ‖u (i + n * d)‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Int.natCast_succ, add_mul, one_mul, ← add_assoc, pow_succ, mul_assoc]
      exact ih.trans (mul_le_mul_of_nonneg_left (he _) (pow_nonneg ha _))
  exact hpow.trans (mul_le_mul_of_nonneg_left (hb n) (pow_nonneg ha _))

/-- The contracting component stays bounded on each future half of a
backward trajectory, with a bound depending on its initial value. Thus
the expanding component of a bounded trajectory must vanish everywhere.
The remaining trajectory contracts from arbitrarily early times. -/
theorem noBounded (H : HyperbolicPair T G E F) : NoBounded T G := by
  intro z v hz hb hv
  obtain ⟨N, a, _, ha, hlt, he, hf⟩ := H.gap
  choose e f hsum huniq using fun i => Submodule.existsUnique_add_of_isCompl (H.split (z i)) (v i)
  let u (i : ℤ) : V := e i
  let w (i : ℤ) : V := f i
  have step (i : ℤ) : u (i + 1) = G (z i) (u i) ∧ w (i + 1) = G (z i) (w i) := by
    have hu : G (z i) (u i) ∈ E (z (i + 1)) := by
      rw [hz]
      exact H.left _ _ (e i).property
    have hw : G (z i) (w i) ∈ F (z (i + 1)) := by
      rw [hz]
      exact H.right _ _ (f i).property
    obtain ⟨h₁, h₂⟩ := huniq (i + 1) ⟨_, hu⟩ ⟨_, hw⟩ (by
      change G (z i) (u i) + G (z i) (w i) = _
      rw [← map_add, show u i + w i = v i from hsum i, hv])
    exact ⟨congrArg Subtype.val h₁.symm, congrArg Subtype.val h₂.symm⟩
  have hc (i : ℤ) : ‖u (i + N)‖ ≤ a * ‖u i‖ := by
    rw [← linearSegment_eq hz (fun j => (step j).1) i N]
    exact he _ _ (e i).property
  have hx (i : ℤ) : ‖w i‖ ≤ a * ‖w (i + N)‖ := by
    rw [← linearSegment_eq hz (fun j => (step j).2) i N]
    exact hf _ _ (f i).property
  have hw (i : ℤ) : w i = 0 := by
    refine zero_of_bounded (C := 1 + ‖u i‖) ha hlt N i hx fun n => ?_
    have hbound : ‖u (i + n * (N : ℤ))‖ ≤ ‖u i‖ := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Int.natCast_succ, add_mul, one_mul, ← add_assoc]
        exact (hc _).trans ((mul_le_of_le_one_left (norm_nonneg _) hlt.le).trans ih)
    have hsub (j : ℤ) : w j = v j - u j := eq_sub_iff_add_eq.mpr
      ((add_comm _ _).trans (hsum j))
    rw [hsub]
    exact (norm_sub_le _ _).trans (add_le_add (hb _) hbound)
  have heq : u = v := by
    funext i
    have hi : u i + w i = v i := hsum i
    simpa [hw] using hi
  rw [heq] at hc
  refine zero_of_bounded (C := 1) ha hlt (-(N : ℤ)) 0 ?_ (fun _ => hb _)
  intro j
  simpa using hc (j + -(N : ℤ))

end HyperbolicPair
end LedrappierYoung
