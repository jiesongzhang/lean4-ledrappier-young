import LedrappierYoung.VariableWindow
import LedrappierYoung.MovingChart

/-!
# Chord estimates at the middle of a finite chart segment

Weight each chord by the same exponential rate in the spectral gap.
A weighted chord controlled by the slow component grows towards the
next iterate. For the other components the previous iterate suffices.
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

/-- Multiplication by an exponential weight makes the two one-sided
bounds into a single strict contraction towards the endpoints. -/
private theorem weighted_midpoint_bound {d : ℕ → ℝ} {s β : ℝ} {l : ℕ}
    (hs : 0 < s) (hd : 0 ≤ d 0)
    (hw : ∀ i : ℕ, 1 ≤ i → i + 1 ≤ 2 * l →
      d i ≤ Real.exp (β - s) * d (i + 1) ∨ d i ≤ Real.exp (-(s + β)) * d (i - 1)) :
    scale β l * d l ≤ scale (-s) l * max (d 0) (scale β (2 * l) * d (2 * l)) := by
  let e (i : ℕ) := scale β i * d i
  have hz : e 0 = d 0 := by simp [e, scale]
  rw [← hz]
  refine midpoint_bound (d := e) (l := l) hs (by rwa [hz]) ?_
  intro i hi hi'
  rcases hw i hi hi' with h | h
  · have hstep : scale β i * Real.exp (β - s) = Real.exp (-s) * scale β (i + 1) := by
      rw [scale, scale, ← Real.exp_add, ← Real.exp_add, Nat.cast_succ]
      congr 1
      ring
    refine (mul_le_mul_of_nonneg_left h (scale_pos β i).le).trans ?_
    rw [← mul_assoc, hstep, mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_pos _).le
  · have hstep : scale β i * Real.exp (-(s + β)) = Real.exp (-s) * scale β (i - 1) := by
      rw [scale, scale, ← Real.exp_add, ← Real.exp_add, Nat.cast_sub hi, Nat.cast_one]
      congr 1
      ring
    refine (mul_le_mul_of_nonneg_left h (scale_pos β i).le).trans ?_
    rw [← mul_assoc, hstep, mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.exp_pos _).le

/-- A spectral gap around β gives a midpoint estimate for the weighted
chord. Only the reference point needs to be regular. -/
theorem Atlas.weighted_midpoint (H : G.Atlas T Y pairs g θ B C)
    (P : G.Estimates Y τ a b g η r κ R)
    {s β : ℝ} (hs : 0 < s) (h1 : s + β ≤ a + η) (h2 : τ - η ≤ β - s) (hθ : 0 ≤ θ)
    {z : X} (hz : z ∈ Y) (x y : X) (l : ℕ)
    (hx : ∀ i : ℕ, i ≤ 2 * l → T.symm^[i] x ∈ G.domain z i)
    (hy : ∀ i : ℕ, i ≤ 2 * l → T.symm^[i] y ∈ G.domain z i) :
    scale β l * dist (T.symm^[l] x) (T.symm^[l] y) ≤ (B * C z) * scale (3 * θ - s) l *
      max (dist x y) (scale β (2 * l) * dist (T.symm^[2 * l] x) (T.symm^[2 * l] y)) := by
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
  have hsr : s + β ≤ r := h1.trans (P.middle_gap.trans (P.fast_gap.trans P.weight.fast).le)
  have hw (i : ℕ) (hi : 1 ≤ i) (hi' : i + 1 ≤ 2 * l) :
      d i ≤ Real.exp (β - s) * d (i + 1) ∨ d i ≤ Real.exp (-(s + β)) * d (i - 1) := by
    by_cases hslow : d i ≤ dist (u i).2.2 (v i).2.2
    · have h := (P.step z hz i).slow _ (hu i (by omega)) _ (hv i (by omega)) hslow
      rw [hu' i hi', hv' i hi'] at h
      have hnext : dist (u (i + 1)).2.2 (v (i + 1)).2.2 ≤ d (i + 1) := by
        unfold d
        rw [Prod.dist_eq, Prod.dist_eq]
        exact le_max_of_le_right (le_max_right _ _)
      exact Or.inl (hslow.trans (h.trans
        (mul_le_mul (Real.exp_le_exp.mpr h2) hnext dist_nonneg (Real.exp_pos _).le)))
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
      exact Or.inr (hbound.trans (max_le
        (hf.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hsr)) dist_nonneg))
        (hm.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg h1)) dist_nonneg))))
  let D := max (dist x y) (scale β (2 * l) * dist (T.symm^[2 * l] x) (T.symm^[2 * l] y))
  have hB := zero_le_one.trans H.size
  have hC := hB.trans (H.distortion z)
  have hbound : max (d 0) (scale β (2 * l) * d (2 * l)) ≤ C z * scale θ (2 * l) * D := by
    apply max_le
    · have h : d 0 ≤ C z * scale θ 0 * dist x y :=
        H.read_bound z hz 0 _ (hx 0 (by omega)) _ (hy 0 (by omega))
      have hθ' : scale θ 0 ≤ scale θ (2 * l) := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.zero_le _)) hθ)
      exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_left hθ' hC)
        (le_max_left _ _) dist_nonneg (mul_nonneg hC (scale_pos _ _).le))
    · have h : d (2 * l) ≤ C z * scale θ (2 * l) *
          dist (T.symm^[2 * l] x) (T.symm^[2 * l] y) :=
        H.read_bound z hz _ _ (hx _ le_rfl) _ (hy _ le_rfl)
      refine (mul_le_mul_of_nonneg_left h (scale_pos β (2 * l)).le).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (mul_nonneg hC (scale_pos _ _).le)
  have hmid := (weighted_midpoint_bound (d := d) (β := β) (l := l) hs dist_nonneg hw).trans
    (mul_le_mul_of_nonneg_left hbound (scale_pos _ _).le)
  have hi := H.inverse_bound z hz l _ (hx _ (by omega)) _ (hy _ (by omega))
  refine (mul_le_mul_of_nonneg_left hi (scale_pos β l).le).trans ?_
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
  have hz' (n : ℕ) : scale 0 n = 1 := by simp [scale]
  simpa only [hz', one_mul] using H.weighted_midpoint (β := 0) P hs
    (by rwa [add_zero]) (by rwa [zero_sub]) hθ hz x y l hx hy

end LedrappierYoung.MovingChart
