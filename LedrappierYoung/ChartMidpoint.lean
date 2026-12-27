import LedrappierYoung.VariableWindow
import LedrappierYoung.MovingChart

/-!
# Chord estimates at the middle of a finite chart segment

A chord controlled by the slow component grows in one direction. For a
chord controlled by the other components the previous iterate suffices.
Applying the maximum principle before changing back to physical distances
keeps the distortion cost independent of the number of cone switches.
-/

namespace LedrappierYoung.MovingChart

/-- Sharp boundary version of the window estimate for unit jumps.
The largest value occurs at an endpoint, and trimming one step from
each end improves the bound by the exact contraction factor. -/
private theorem midpoint_bound {d : ℕ → ℝ} {s : ℝ} {l : ℕ}
    (hs : 0 < s) (hd : 0 ≤ d 0)
    (hw : ∀ i : ℕ, 1 ≤ i → i + 1 ≤ 2 * l →
      d i ≤ Real.exp (-s) * max (d (i - 1)) (d (i + 1))) :
    d l ≤ scale (-s) l * max (d 0) (d (2 * l)) := by
  let c := max (d 0) (d (2 * l))
  have base (i : ℕ) (hi : i ≤ 2 * l) : d i ≤ c := by
    obtain ⟨j, hj, hj'⟩ :=
      (Finset.Iic (2 * l)).exists_max_image d Finset.nonempty_Iic
    have hm (k : ℕ) (hk : k ≤ 2 * l) := hj' k (Finset.mem_Iic.mpr hk)
    refine (hm i hi).trans ?_
    have hjl := Finset.mem_Iic.mp hj
    by_contra! h
    have hp : 0 < d j := (hd.trans (le_max_left _ _)).trans_lt h
    have hj₀ : j ≠ 0 := by
      rintro rfl
      exact h.not_ge (le_max_left _ _)
    have hj₁ : j ≠ 2 * l := by
      rintro rfl
      exact h.not_ge (le_max_right _ _)
    have hb := hw j (by omega) (by omega)
    exact (mul_lt_of_lt_one_left hp (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs))).not_ge
      (hb.trans (mul_le_mul_of_nonneg_left
        (max_le (hm _ (by omega)) (hm _ (by omega))) (Real.exp_pos _).le))
  have trim (k : ℕ) : ∀ i : ℕ, k ≤ i → i + k ≤ 2 * l → d i ≤ scale (-s) k * c := by
    induction k with
    | zero =>
      intro i _ hi
      simpa [scale] using base i hi
    | succ k ih =>
      intro i hi hi'
      refine (hw i (by omega) (by omega)).trans ?_
      rw [scale, Nat.cast_succ, add_mul, one_mul, add_comm _ (-s), Real.exp_add, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (max_le (ih (i - 1) (by omega) (by omega)) (ih (i + 1) (by omega) (by omega)))
        (Real.exp_pos _).le
  exact trim l l le_rfl (by omega)

variable {X S W U : Type} [MetricSpace X]
    [NormedAddCommGroup S] [NormedAddCommGroup W] [NormedAddCommGroup U]
    [NormedSpace ℝ W] [NormedSpace ℝ U]
    [MeasurableSpace X] [MeasurableSpace S] [MeasurableSpace W] [MeasurableSpace U]
    {G : MovingChart X S W U} {T : X ≃ X} {Y : Set X} {pairs : X → X → Prop}
    {τ a b g θ B η r κ R : ℝ} {C : X → ℝ}

/-- Weight the chord at time `i` by `exp (i * ω)`. Relative to this
weight the fast and middle components contract backwards and a
dominant slow component expands. -/
theorem Atlas.weighted_midpoint (H : G.Atlas T Y pairs g θ B C)
    (P : G.Estimates Y τ a b g η r κ R)
    {s ω : ℝ} (hs : 0 < s) (h1 : s ≤ a + η - ω) (h2 : τ - η - ω ≤ -s) (hθ : 0 ≤ θ)
    {z : X} (hz : z ∈ Y) (x y : X) (l : ℕ)
    (hx : ∀ i : ℕ, i ≤ 2 * l → T.symm^[i] x ∈ G.domain z i)
    (hy : ∀ i : ℕ, i ≤ 2 * l → T.symm^[i] y ∈ G.domain z i) :
    scale ω l * dist (T.symm^[l] x) (T.symm^[l] y) ≤ (B * C z) * scale (3 * θ - s) l *
      max (dist x y) (scale ω (2 * l) * dist (T.symm^[2 * l] x) (T.symm^[2 * l] y)) := by
  let u := G.path T z x
  let v := G.path T z y
  let d (i : ℕ) := dist (u i) (v i)
  have hu (i : ℕ) (hi : i ≤ 2 * l) : u i ∈ G.K z i := H.image z hz i (hx i hi)
  have hv (i : ℕ) (hi : i ≤ 2 * l) : v i ∈ G.K z i := H.image z hz i (hy i hi)
  have hu' (i : ℕ) (hi : i + 1 ≤ 2 * l) : G.F z i (u i) = u (i + 1) :=
    (H.transition z hz i _ (hx i (by omega)) _ (hx _ hi)).mpr
      (Function.iterate_succ_apply' T.symm i x).symm
  have hv' (i : ℕ) (hi : i + 1 ≤ 2 * l) : G.F z i (v i) = v (i + 1) :=
    (H.transition z hz i _ (hy i (by omega)) _ (hy _ hi)).mpr
      (Function.iterate_succ_apply' T.symm i y).symm
  let e (i : ℕ) := scale ω i * d i
  have hsr : s + ω ≤ r :=
    (le_sub_iff_add_le.mp h1).trans (P.middle_gap.trans (P.fast_gap.trans P.weight.fast).le)
  have hw (i : ℕ) (hi : 1 ≤ i) (hi' : i + 1 ≤ 2 * l) :
      e i ≤ Real.exp (-s) * max (e (i - 1)) (e (i + 1)) := by
    by_cases hslow : d i ≤ dist (u i).2.2 (v i).2.2
    · have h := (P.step z hz i).slow _ (hu i (by omega)) _ (hv i (by omega)) hslow
      rw [hu' i hi', hv' i hi'] at h
      have hnext : dist (u (i + 1)).2.2 (v (i + 1)).2.2 ≤ d (i + 1) := by
        unfold d
        rw [Prod.dist_eq, Prod.dist_eq]
        exact le_max_of_le_right (le_max_right _ _)
      have he : scale ω i * Real.exp (τ - η) ≤ Real.exp (-s) * scale ω (i+1) := by
        rw [scale, scale, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, Nat.cast_succ]
        linarith only [h2]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_pos _).le)
      refine (mul_le_mul_of_nonneg_left (hslow.trans h) (scale_pos ω i).le).trans ?_
      unfold e
      rw [← mul_assoc, ← mul_assoc]
      exact mul_le_mul he hnext dist_nonneg (mul_nonneg (Real.exp_pos _).le (scale_pos _ _).le)
    · have hprev : i - 1 + 1 ≤ 2 * l := by omega
      have hf := (P.step z hz (i - 1)).fast _ (hu _ (by omega)) _ (hv _ (by omega))
      have hm := (P.step z hz (i - 1)).middle _ (hu _ (by omega)) _ (hv _ (by omega))
      rw [hu' _ hprev, hv' _ hprev, Nat.sub_add_cancel hi] at hf hm
      have hbound : d i ≤ max (dist (u i).1 (v i).1) (dist (u i).2.1 (v i).2.1) := by
        have he : d i = max (max (dist (u i).1 (v i).1) (dist (u i).2.1 (v i).2.1))
            (dist (u i).2.2 (v i).2.2) := by
          unfold d
          rw [Prod.dist_eq, Prod.dist_eq, max_assoc]
        exact (max_choice _ _).elim (fun h => (he.trans h).le)
          (fun h => (hslow (he.trans h).le).elim)
      have hprev' : d i ≤ Real.exp (-(s + ω)) * d (i - 1) :=
        hbound.trans (max_le
          (hf.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hsr)) dist_nonneg))
          (hm.trans (mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (neg_le_neg (le_sub_iff_add_le.mp h1))) dist_nonneg)))
      have he : scale ω i * Real.exp (-(s + ω)) = Real.exp (-s) * scale ω (i-1) := by
        rw [scale, scale, ← Real.exp_add, ← Real.exp_add, Nat.cast_sub hi, Nat.cast_one]
        congr 1
        ring
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.exp_pos _).le)
      refine (mul_le_mul_of_nonneg_left hprev' (scale_pos ω i).le).trans_eq ?_
      rw [← mul_assoc, he, mul_assoc]
  let D := max (dist x y) (scale ω (2 * l) * dist (T.symm^[2 * l] x) (T.symm^[2 * l] y))
  have hB := zero_le_one.trans H.size
  have hC := hB.trans (H.distortion z)
  have hbound : max (e 0) (e (2 * l)) ≤ C z * scale θ (2 * l) * D := by
    apply max_le
    · have h : d 0 ≤ C z * scale θ 0 * dist x y :=
        H.read_bound z hz 0 _ (hx 0 (by omega)) _ (hy 0 (by omega))
      have hθ' : scale θ 0 ≤ scale θ (2 * l) := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.zero_le _)) hθ)
      rw [show e 0 = d 0 by simp [e, scale]]
      exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_left hθ' hC)
        (le_max_left _ _) dist_nonneg (mul_nonneg hC (scale_pos _ _).le))
    · refine (mul_le_mul_of_nonneg_left
        (H.read_bound z hz _ _ (hx _ le_rfl) _ (hy _ le_rfl)) (scale_pos ω _).le).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (mul_nonneg hC (scale_pos _ _).le)
  have hmid := (midpoint_bound (d := e) (l := l) hs
    (mul_nonneg (scale_pos _ _).le dist_nonneg) hw).trans
    (mul_le_mul_of_nonneg_left hbound (scale_pos _ _).le)
  refine (mul_le_mul_of_nonneg_left
    (H.inverse_bound z hz l _ (hx _ (by omega)) _ (hy _ (by omega))) (scale_pos ω l).le).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left hmid (mul_nonneg hB (scale_pos _ _).le)).trans_eq ?_
  have he : scale θ l * scale (-s) l * scale θ (2 * l) = scale (3 * θ - s) l := by
    simp only [scale, ← Real.exp_add, Nat.cast_mul, Nat.cast_ofNat]
    congr 1
    ring
  rw [← he]
  change B * scale θ l * (scale (-s) l * (C z * scale θ (2 * l) * D)) =
    B * C z * (scale θ l * scale (-s) l * scale θ (2 * l)) * D
  ring

/-- The two comparison points only have to stay in the reference charts
on the finite segment. The loss is one inverse chart distortion at time
`l` and at most two units of chart distortion at the endpoints. -/
theorem Atlas.midpoint (H : G.Atlas T Y pairs g θ B C)
    (P : G.Estimates Y τ a b g η r κ R)
    {s : ℝ} (hs : 0 < s) (h1 : s ≤ a + η) (h2 : τ - η ≤ -s) (hθ : 0 ≤ θ)
    {z : X} (hz : z ∈ Y) (x y : X) (l : ℕ)
    (hx : ∀ i : ℕ, i ≤ 2 * l → T.symm^[i] x ∈ G.domain z i)
    (hy : ∀ i : ℕ, i ≤ 2 * l → T.symm^[i] y ∈ G.domain z i) :
    dist (T.symm^[l] x) (T.symm^[l] y) ≤ (B * C z) * scale (3 * θ - s) l *
      max (dist x y) (dist (T.symm^[2 * l] x) (T.symm^[2 * l] y)) := by
  simpa only [scale, mul_zero, Real.exp_zero, one_mul] using
    H.weighted_midpoint P (ω := 0) hs (by rwa [sub_zero]) (by rwa [sub_zero]) hθ hz x y l hx hy

end LedrappierYoung.MovingChart
