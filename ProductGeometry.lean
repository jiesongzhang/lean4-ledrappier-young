import SmoothDynamics.TwoSpeed
import BothTimes
import SlowSequence
import BallComparison

/-!
# Two dynamical scales on a product with an arbitrary invariant joining

For the fast and slow factors, separately choose small finite observations with
subexponential boundary losses for their marginal measures. The past of the pair
defines the full plaque. Fixing the slow coordinate defines its fast subplaque.
Inside the full plaque the appropriate rectangles have two different time horizons,
chosen so that the widths have the same exponential rate. All balls use the
ambient maximum metric. No independence of the two coordinates is needed.
-/

open MeasureTheory Filter Set Metric
open SmoothDynamics SmoothDynamics.Subordinate SmoothDynamics.GrowthTransport
open InvariantGraphs.SingleRate
open scoped Topology
namespace InvariantGraphs.ProductGeometry

section Rates
variable {a b : ℕ → ℝ} {h θ : ℝ} {k : ℕ → ℕ}

/-- Time change along a positive fraction of a block. -/
theorem rate_subseq (ha : HasRate a h) (hk : Tendsto k atTop atTop)
    (ht : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 θ)) :
    HasRate (fun n => a (k n)) (θ * h) := by
  refine ⟨hk.eventually ha.1, (ht.mul (ha.2.comp hk)).congr' ?_⟩
  filter_upwards [hk.eventually (eventually_gt_atTop 0)] with n hn
  have hn' : (k n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  simp only [Function.comp_apply, div_eq_inv_mul, ← mul_assoc, mul_inv_cancel_right₀ hn']

theorem rate_min (ha : HasRate a h) (hb : HasRate b h) :
    HasRate (fun n => min (a n) (b n)) h := by
  refine ⟨(ha.1.and hb.1).mono fun _ hx => lt_min hx.1 hx.2, ?_⟩
  have he := ha.2.min hb.2
  rw [min_self] at he
  apply he.congr'
  filter_upwards [ha.1, hb.1] with n h1 h2
  rcases le_total (a n) (b n) with hn | hn
  · rw [min_eq_left hn, min_eq_left (mul_le_mul_of_nonneg_left
      (Real.log_le_log h1 hn) (inv_nonneg.mpr (Nat.cast_nonneg n)))]
  · rw [min_eq_right hn, min_eq_right (mul_le_mul_of_nonneg_left
      (Real.log_le_log h2 hn) (inv_nonneg.mpr (Nat.cast_nonneg n)))]

theorem rate_max (ha : HasRate a h) (hb : HasRate b h) :
    HasRate (fun n => max (a n) (b n)) h := by
  refine ⟨ha.1.mono fun _ hx => hx.trans_le (le_max_left _ _), ?_⟩
  have he := ha.2.max hb.2
  rw [max_self] at he
  apply he.congr'
  filter_upwards [ha.1, hb.1] with n h1 h2
  rcases le_total (a n) (b n) with hn | hn
  · rw [max_eq_right hn, max_eq_right (mul_le_mul_of_nonneg_left
      (Real.log_le_log h1 hn) (inv_nonneg.mpr (Nat.cast_nonneg n)))]
  · rw [max_eq_left hn, max_eq_left (mul_le_mul_of_nonneg_left
      (Real.log_le_log h2 hn) (inv_nonneg.mpr (Nat.cast_nonneg n)))]

/-- A single deterministic choice of horizons works for every typical point. -/
theorem exists_horizon (hθ : 0 < θ) (hθ' : θ ≤ 1) :
    ∃ k : ℕ → ℕ, (∀ n, k n ≤ n) ∧ Tendsto k atTop atTop ∧
      Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 θ) := by
  refine ⟨fun n => ⌊θ * n⌋₊, fun n => Nat.floor_le_of_le ?_,
    tendsto_nat_floor_mul_atTop _ hθ,
    (tendsto_nat_floor_mul_div_atTop hθ.le).comp tendsto_natCast_atTop_atTop⟩
  exact mul_le_of_le_one_left (Nat.cast_nonneg _) hθ'

end Rates

section Marginal
variable {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z] {π : Z → X}
  {f : X → X} {T : Z → Z} {μ : Measure Z}

/-- Invariance passes to any measurable factor of the joining. -/
theorem marginal (hT : MeasurePreserving T μ μ) (hπ : Measurable π)
    (hf : Measurable f) (h : Function.Semiconj π T f) :
    MeasurePreserving f (μ.map π) (μ.map π) := by
  refine ⟨hf, ?_⟩
  rw [Measure.map_map hf hπ, show f ∘ π = π ∘ T from funext fun x => (h x).symm,
    ← Measure.map_map hπ hT.measurable, hT.map_eq]

end Marginal

section Single
variable {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ] {f : X ≃ X} {ε ρ : ℝ}

def Squeezed {Z : Type} [MetricSpace Z] (x : Z) (P : Set Z) (C : ℕ → Set Z) (h : ℝ) : Prop :=
  ∃ r s : ℕ → ℝ, HasRate r h ∧ HasRate s h ∧
    ∀ᶠ n in atTop, r n ≤ s n ∧ ball x (r n) ∩ P ⊆ C n ∧ C n ⊆ ball x (s n)

/-- Squeeze a single factor's refined past cylinders. -/
theorem factor (hf : MeasurePreserving f μ μ) (hi : MeasurePreserving f.symm μ μ)
    (hε : 0 < ε) (hρ : 0 < ρ) (hlt : ρ < 1)
    (hfwd : ∀ x y, ρ * dist (f x) (f y) ≤ dist x y) (hc : ContractsPast f ε ρ) :
    ∃ k : ℕ, ∃ a : X → Fin k → Bool, Measurable a ∧
      Function.Injective (fun x (n : ℕ) => past f a (f^[n] x)) ∧
      LocallySubordinate μ f ε ρ (past f a) ∧
      ∀ᵐ x ∂μ, Squeezed x {y | past f a y = past f a x}
        (ConditionalCylinder.atom f (past f a) x) (Real.log ρ) := by
  obtain ⟨w, hw, hw', hsum, hw0⟩ := exists_slow
  obtain ⟨k, a, ha, hdiam, hclear⟩ := both_times hf hi hε hρ hlt hw hsum
  refine ⟨k, a, ha, names_injective hρ.le hlt hc hdiam, ?_, ?_⟩
  · filter_upwards [hclear] with x hx
    obtain ⟨δ, hd, hb⟩ := hx.2
    exact ⟨δ, hd, plaque_subset_atom hρ hb, atom_subset_plaque hc hdiam x⟩
  · filter_upwards [hclear] with x hx
    obtain ⟨δ, hd⟩ := hx.1
    let r n := min δ ε * w n * ρ ^ n
    let s (n : ℕ) := ε * ρ ^ n
    refine ⟨r, s, ?_, ?_, ?_⟩
    · simpa only [r, zero_add] using
        ((hasRate_const (lt_min hd.1 hε)).mul hw0).mul (pow_rate hρ)
    · simpa only [s, zero_add] using (hasRate_const hε).mul (pow_rate hρ)
    filter_upwards [hsum.tendsto_atTop_zero.eventually_lt_const zero_lt_one] with n hn
    have he : min δ ε * w n ≤ ε :=
      (mul_le_of_le_one_right (lt_min hd.1 hε).le hn.le).trans (min_le_right _ _)
    exact ⟨mul_le_mul_of_nonneg_right he (pow_nonneg hρ.le _),
      inclusions hρ hlt hfwd hc hdiam hw hw' hd n⟩
end Single

open SmoothDynamics.TwoSpeed
section Names
variable {X Y I J : Type} {f : X ≃ X} {g : Y ≃ Y} {a : X → I} {b : Y → J}
    {z w : X × Y}

private theorem prod_iter (f : X ≃ X) (g : Y ≃ Y) (n : ℕ) (x : X × Y) :
    (f.prodCongr g)^[n] x = (f^[n] x.1, g^[n] x.2) := by
  change (Prod.map f g)^[n] x = _
  rw [Prod.map_iterate]
  rfl

theorem joint_iff :
    past (f.prodCongr g) (Prod.map a b) w = past (f.prodCongr g) (Prod.map a b) z ↔
      past f a w.1 = past f a z.1 ∧ past g b w.2 = past g b z.2 := by
  simp only [funext_iff, past, Equiv.prodCongr_symm, prod_iter, Prod.map_apply, Prod.mk.injEq,
    forall_and]

private theorem slow_iff :
    past (f.prodCongr g) (Prod.snd ∘ Prod.map a b) w =
      past (f.prodCongr g) (Prod.snd ∘ Prod.map a b) z ↔ past g b w.2 = past g b z.2 := by
  simp only [funext_iff, past, Equiv.prodCongr_symm, prod_iter, Function.comp_apply,
    Prod.map_apply]

theorem joint_injective (hi : Function.Injective (fun x (n : ℕ) => past f a (f^[n] x)))
    (hj : Function.Injective (fun y (n : ℕ) => past g b (g^[n] y))) :
    Function.Injective (fun z (n : ℕ) => past (f.prodCongr g) (Prod.map a b)
      ((f.prodCongr g)^[n] z)) := by
  intro z w h
  rw [funext_iff] at h
  simp only [joint_iff, prod_iter, forall_and] at h
  exact Prod.ext (hi (funext h.1)) (hj (funext h.2))

private theorem prev {x y : Y} {k n : ℕ} (h : k ≤ n)
    (he : past g b (g^[n] y) = past g b (g^[n] x)) :
    past g b (g^[k] y) = past g b (g^[k] x) := by
  induction n, h using Nat.le_induction with
  | base => exact he
  | succ n _ ih =>
    apply ih
    ext i
    simpa only [Function.iterate_succ_apply', past_succ] using congrFun he (i+1)

theorem fast_iff (hj : Function.Injective (fun y (n : ℕ) => past g b (g^[n] y))) :
    fast (f.prodCongr g) (Prod.map a b) Prod.snd w =
      fast (f.prodCongr g) (Prod.map a b) Prod.snd z ↔
    past f a w.1 = past f a z.1 ∧ w.2 = z.2 := by
  simp only [fast, Prod.mk.injEq, joint_iff, prod_iter, Prod.map_apply]
  constructor
  · rintro ⟨⟨hx, hy⟩, ht⟩
    refine ⟨hx, hj ?_⟩
    change (fun n : ℕ => past g b (g^[n] w.2)) = (fun n => past g b (g^[n] z.2))
    funext n
    induction n with
    | zero => exact hy
    | succ n ih =>
      funext m
      cases m with
      | zero => exact congrFun ht (n+1)
      | succ m =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', past_succ, past_succ]
        exact congrFun ih m
  · rintro ⟨hx, hy⟩
    rw [hy]
    exact ⟨⟨hx, rfl⟩, rfl⟩

private theorem fast_n_iff (hj : Function.Injective (fun y (n : ℕ) => past g b (g^[n] y)))
    (n : ℕ) :
    fast (f.prodCongr g) (Prod.map a b) Prod.snd ((f.prodCongr g)^[n] w) =
      fast (f.prodCongr g) (Prod.map a b) Prod.snd ((f.prodCongr g)^[n] z) ↔
    past f a (f^[n] w.1) = past f a (f^[n] z.1) ∧ w.2 = z.2 := by
  rw [fast_iff hj, prod_iter, prod_iter]
  exact and_congr_right fun _ => (g.injective.iterate n).eq_iff

theorem rect_iff {k n : ℕ} (h : k ≤ n) :
    w ∈ rect (f.prodCongr g) (Prod.map a b) Prod.snd z k n ↔
      past f a (f^[k] w.1) = past f a (f^[k] z.1) ∧
      past g b (g^[n] w.2) = past g b (g^[n] z.2) := by
  simp only [rect, mem_ofPred_eq, joint_iff, slow_iff, prod_iter]
  exact ⟨fun h' => ⟨h'.1.1, h'.2⟩, fun h' => ⟨⟨h'.1, prev h h'.2⟩, h'.2⟩⟩
end Names

section Metric
variable {X Y I J : Type} [MetricSpace X] [MetricSpace Y]
    {f : X ≃ X} {g : Y ≃ Y} {a : X → I} {b : Y → J} {z : X × Y}
    {k : ℕ → ℕ} {χf χs : ℝ}

private theorem fits_fast
    (hj : Function.Injective (fun y (n : ℕ) => past g b (g^[n] y)))
    (hx : Squeezed z.1 {x | past f a x = past f a z.1}
      (ConditionalCylinder.atom f (past f a) z.1) (-χf)) :
    Fits (fast (f.prodCongr g) (Prod.map a b) Prod.snd) z
      (fun n => {w | fast (f.prodCongr g) (Prod.map a b) Prod.snd ((f.prodCongr g)^[n] w) =
        fast (f.prodCongr g) (Prod.map a b) Prod.snd ((f.prodCongr g)^[n] z)}) χf := by
  obtain ⟨r, s, hr, hs, h⟩ := hx
  refine ⟨r, s, hr, hs, ?_⟩
  filter_upwards [h, hs.1] with n hn hs'
  refine ⟨hn.1, ?_, ?_⟩
  · rintro w ⟨hb, hf⟩
    obtain ⟨hx, hy⟩ := (fast_iff hj).mp hf
    apply (fast_n_iff hj n).mpr
    rw [mem_ball, Prod.dist_eq, max_lt_iff] at hb
    exact ⟨hn.2.1 ⟨mem_ball.mpr hb.1, hx⟩, hy⟩
  · rintro w ⟨he, _⟩
    obtain ⟨hx, hy⟩ := (fast_n_iff hj n).mp he
    rw [mem_ball, Prod.dist_eq, max_lt_iff, hy, dist_self]
    exact ⟨mem_ball.mp (hn.2.2 hx), hs'⟩

private theorem fits_full (hχ : 0 < χf)
    (hk : ∀ n, k n ≤ n) (ht : Tendsto k atTop atTop)
    (ht' : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 (χs / χf)))
    (hx : Squeezed z.1 {x | past f a x = past f a z.1}
      (ConditionalCylinder.atom f (past f a) z.1) (-χf))
    (hy : Squeezed z.2 {y | past g b y = past g b z.2}
      (ConditionalCylinder.atom g (past g b) z.2) (-χs)) :
    Fits (past (f.prodCongr g) (Prod.map a b)) z
      (fun n => rect (f.prodCongr g) (Prod.map a b) Prod.snd z (k n) n) χs := by
  obtain ⟨r, s, hr, hs, h⟩ := hx
  obtain ⟨r', s', hr', hs', h'⟩ := hy
  have ha := rate_subseq hr ht ht'
  have hb := rate_subseq hs ht ht'
  rw [mul_neg, div_mul_cancel₀ _ hχ.ne'] at ha hb
  refine ⟨_, _, rate_min ha hr', rate_max hb hs', ?_⟩
  filter_upwards [ht.eventually h, h'] with n hn hn'
  refine ⟨(min_le_left _ _).trans (hn.1.trans (le_max_left _ _)), ?_, ?_⟩
  · rintro w ⟨hball, he⟩
    obtain ⟨hx, hy⟩ := joint_iff.mp he
    rw [mem_ball, Prod.dist_eq, max_lt_iff] at hball
    apply (rect_iff (hk n)).mpr
    exact ⟨hn.2.1 ⟨mem_ball.mpr (lt_min_iff.mp hball.1).1, hx⟩,
      hn'.2.1 ⟨mem_ball.mpr (lt_min_iff.mp hball.2).2, hy⟩⟩
  · rintro w ⟨he, _⟩
    obtain ⟨hx, hy⟩ := (rect_iff (hk n)).mp he
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(mem_ball.mp (hn.2.2 hx)).trans_le (le_max_left _ _),
      (mem_ball.mp (hn'.2.2 hy)).trans_le (le_max_right _ _)⟩
end Metric

section Plaques
variable {X Y I J : Type} [MetricSpace X] [MetricSpace Y]
    {f : X ≃ X} {g : Y ≃ Y} {a : X → I} {b : Y → J} {z w : X × Y}
    {ρf ρs εf εs δf δs : ℝ}

/-- The fast contracting set fixes the slow coordinate. -/
theorem fast_contracting_iff (hρ : 0 < ρf) (hsep : ρf < ρs)
    (hgwd : ∀ x y, ρs * dist (g x) (g y) ≤ dist x y) :
    w ∈ contracting (f.prodCongr g) ρf z ↔
    w.1 ∈ contracting f ρf z.1 ∧ w.2 = z.2 := by
  have hs := hρ.trans hsep
  constructor
  · intro hw
    have step (n : ℕ) : dist z.2 w.2 * ρs ^ n ≤ dist (g.symm^[n] z.2) (g.symm^[n] w.2) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ',
          mul_left_comm]
        refine (mul_le_mul_of_nonneg_left ih hs.le).trans ?_
        simpa only [g.apply_symm_apply] using
          hgwd (g.symm (g.symm^[n] z.2)) (g.symm (g.symm^[n] w.2))
    have bound (n : ℕ) : dist z.2 w.2 ≤ dist z w * (ρf / ρs) ^ n := by
      rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hs n)]
      have h := hw n
      rw [Equiv.prodCongr_symm, prod_iter, prod_iter, Prod.dist_eq] at h
      exact (step n).trans ((le_max_right _ _).trans h)
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos hρ hs).le
      ((div_lt_one hs).mpr hsep)).const_mul (dist z w)
    rw [mul_zero] at ht
    have he := (dist_le_zero.mp (ge_of_tendsto' ht bound)).symm
    refine ⟨fun n => ?_, he⟩
    have hn := hw n
    rw [Equiv.prodCongr_symm, prod_iter, prod_iter, Prod.dist_eq, Prod.dist_eq] at hn
    simpa only [he, dist_self, max_eq_left dist_nonneg] using hn
  · rintro ⟨hx, hy⟩ n
    rw [Equiv.prodCongr_symm, prod_iter, prod_iter, Prod.dist_eq, Prod.dist_eq]
    simp only [hy, dist_self, max_eq_left dist_nonneg]
    exact hx n

/-- Product contraction at the slow rate follows from contraction in both factors. -/
private theorem contract_pair (hρ : 0 < ρf) (hsep : ρf < ρs)
    (hx : w.1 ∈ contracting f ρf z.1) (hy : w.2 ∈ contracting g ρs z.2) :
    w ∈ contracting (f.prodCongr g) ρs z := by
  intro n
  rw [Equiv.prodCongr_symm, prod_iter, prod_iter, Prod.dist_eq, Prod.dist_eq]
  exact max_le ((hx n).trans (mul_le_mul (le_max_left _ _)
    (pow_le_pow_left₀ hρ.le hsep.le n) (pow_nonneg hρ.le _) (le_max_of_le_left dist_nonneg)))
    ((hy n).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg
      (hρ.trans hsep).le _)))

private theorem fast_sub (hρ : 0 < ρf) (hsep : ρf < ρs)
    (hgwd : ∀ x y, ρs * dist (g x) (g y) ≤ dist x y)
    (hj : Function.Injective (fun y (n : ℕ) => past g b (g^[n] y)))
    (hx : contracting f ρf z.1 ∩ ball z.1 δf ⊆ {w | past f a w = past f a z.1})
    (hx' : {w | past f a w = past f a z.1} ⊆ contracting f ρf z.1 ∩ ball z.1 εf) :
    let A := fast (f.prodCongr g) (Prod.map a b) Prod.snd
    contracting (f.prodCongr g) ρf z ∩ ball z δf ⊆ {w | A w = A z} ∧
      {w | A w = A z} ⊆ contracting (f.prodCongr g) ρf z ∩ ball z εf := by
  constructor
  · rintro w ⟨hw, hb⟩
    rw [mem_ball, Prod.dist_eq, max_lt_iff] at hb
    obtain ⟨hf, he⟩ := (fast_contracting_iff hρ hsep hgwd).mp hw
    exact (fast_iff hj).mpr ⟨hx ⟨hf, mem_ball.mpr hb.1⟩, he⟩
  · intro w hw
    obtain ⟨hf, he⟩ := (fast_iff hj).mp hw
    obtain ⟨hc, hb⟩ := hx' hf
    refine ⟨(fast_contracting_iff hρ hsep hgwd).mpr ⟨hc, he⟩, ?_⟩
    rw [mem_ball, Prod.dist_eq, he, dist_self, max_eq_left dist_nonneg]
    exact mem_ball.mp hb

private theorem full_sub (hρ : 0 < ρf) (hsep : ρf < ρs) (hlt : ρs < 1)
    (hc : ContractsPast f εf ρf) (hd : ContractsPast g εs ρs)
    (hx : contracting f ρf z.1 ∩ ball z.1 δf ⊆ {w | past f a w = past f a z.1})
    (hx' : {w | past f a w = past f a z.1} ⊆ contracting f ρf z.1 ∩ ball z.1 εf)
    (hy : contracting g ρs z.2 ∩ ball z.2 δs ⊆ {w | past g b w = past g b z.2})
    (hy' : {w | past g b w = past g b z.2} ⊆ contracting g ρs z.2 ∩ ball z.2 εs) :
    let A := past (f.prodCongr g) (Prod.map a b)
    contracting (f.prodCongr g) ρs z ∩ ball z (min (min δf δs) (min εf εs)) ⊆
      {w | A w = A z} ∧ {w | A w = A z} ⊆
        contracting (f.prodCongr g) ρs z ∩ ball z (max εf εs) := by
  constructor
  · rintro w ⟨hw, hb⟩
    rw [mem_ball, lt_min_iff, lt_min_iff, lt_min_iff] at hb
    have hsmall (n : ℕ) :
        dist (f.symm^[n] z.1) (f.symm^[n] w.1) < εf ∧
        dist (g.symm^[n] z.2) (g.symm^[n] w.2) < εs := by
      have hn := (hw n).trans (mul_le_of_le_one_right dist_nonneg
        (pow_le_one₀ (hρ.trans hsep).le hlt.le))
      rw [Equiv.prodCongr_symm, prod_iter, prod_iter, Prod.dist_eq, dist_comm z w] at hn
      exact ⟨((le_max_left _ _).trans hn).trans_lt hb.2.1,
        ((le_max_right _ _).trans hn).trans_lt hb.2.2⟩
    rw [Prod.dist_eq] at hb
    exact joint_iff.mpr
      ⟨hx ⟨hc _ _ (fun n => (hsmall n).1), mem_ball.mpr (max_lt_iff.mp hb.1.1).1⟩,
       hy ⟨hd _ _ (fun n => (hsmall n).2), mem_ball.mpr (max_lt_iff.mp hb.1.2).2⟩⟩
  · intro w hw
    obtain ⟨h1, h2⟩ := joint_iff.mp hw
    obtain ⟨hc1, hb1⟩ := hx' h1
    obtain ⟨hc2, hb2⟩ := hy' h2
    refine ⟨contract_pair hρ hsep hc1 hc2, ?_⟩
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(mem_ball.mp hb1).trans_le (le_max_left _ _),
      (mem_ball.mp hb2).trans_le (le_max_right _ _)⟩
end Plaques

section Construction
variable {X Y : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {f : X ≃ X} {g : Y ≃ Y} {μ : Measure (X × Y)} [IsProbabilityMeasure μ]
    {ρf ρs εf εs : ℝ}

/-- Construct finite names simultaneously subordinate to two contraction rates
and squeeze their two kinds of cylinders at the corresponding exponential scales. -/
theorem exists_pair_fits (hT : MeasurePreserving (f.prodCongr g) μ μ)
    (he : 0 < εf) (he' : 0 < εs) (hρ : 0 < ρf) (hsep : ρf < ρs) (hlt : ρs < 1)
    (hfwd : ∀ x y, ρf * dist (f x) (f y) ≤ dist x y)
    (hgwd : ∀ x y, ρs * dist (g x) (g y) ≤ dist x y)
    (hc : ContractsPast f εf ρf) (hd : ContractsPast g εs ρs) :
    let T := f.prodCongr g
    let χf := -Real.log ρf
    let χs := -Real.log ρs
    ∃ i j : ℕ, ∃ a : X → Fin i → Bool, ∃ b : Y → Fin j → Bool,
      Measurable a ∧ Measurable b ∧ Function.Injective (fun y (n : ℕ) => past g b (g^[n] y)) ∧
      let p := Prod.map a b
      Measurable p ∧
      Function.Injective (fun x (n : ℕ) => past T p (T^[n] x)) ∧
      LocallySubordinate μ T εf ρf (fast T p Prod.snd) ∧
      LocallySubordinate μ T (max εf εs) ρs (past T p) ∧
      ∃ k : ℕ → ℕ, (∀ n, k n ≤ n) ∧
      Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 (χs / χf)) ∧
      (∀ᵐ x ∂μ, Fits (fast T p Prod.snd) x
        (fun n => {y | fast T p Prod.snd (T^[n] y) = fast T p Prod.snd (T^[n] x)}) χf) ∧
      (∀ᵐ x ∂μ, Fits (past T p) x (fun n => rect T p Prod.snd x (k n) n) χs) := by
  have hs := hρ.trans hsep
  have hχf := neg_pos.mpr (Real.log_neg hρ (hsep.trans hlt))
  have hχs := neg_pos.mpr (Real.log_neg hs hlt)
  obtain ⟨k, hk, ht, ht'⟩ := exists_horizon (div_pos hχs hχf)
    ((div_le_one hχf).mpr (neg_le_neg (Real.log_lt_log hρ hsep).le))
  obtain ⟨z, _⟩ := (ae_of_all μ fun _ => True.intro).exists
  have hi : Measurable (f.prodCongr g).symm := by
    have hemb := hT.measurable.measurableEmbedding (f.prodCongr g).injective
    apply hemb.measurable_comp_iff.mp
    rw [show (f.prodCongr g) ∘ (f.prodCongr g).symm = id from
      funext (f.prodCongr g).apply_symm_apply]
    exact measurable_id
  let e : (X × Y) ≃ᵐ (X × Y) := ⟨f.prodCongr g, hT.measurable, hi⟩
  have hi' : MeasurePreserving (f.prodCongr g).symm μ μ := MeasurePreserving.symm e hT
  have hf : Measurable f :=
    (hT.measurable.comp (measurable_prodMk_right (y := z.2))).fst
  have hg : Measurable g :=
    (hT.measurable.comp (measurable_prodMk_left (x := z.1))).snd
  have hf' : Measurable f.symm :=
    (hi.comp (measurable_prodMk_right (y := z.2))).fst
  have hg' : Measurable g.symm :=
    (hi.comp (measurable_prodMk_left (x := z.1))).snd
  obtain ⟨i, a, ha, hi₁, hs₁, hr₁⟩ := factor
    (marginal hT measurable_fst hf (fun _ => rfl))
    (marginal hi' measurable_fst hf' (fun _ => rfl))
    he hρ (hsep.trans hlt) hfwd hc
  obtain ⟨j, b, hb, hi₂, hs₂, hr₂⟩ := factor
    (marginal hT measurable_snd hg (fun _ => rfl))
    (marginal hi' measurable_snd hg' (fun _ => rfl))
    he' hs hlt hgwd hd
  have hsub₁ := ae_of_ae_map measurable_fst.aemeasurable hs₁
  have hsub₂ := ae_of_ae_map measurable_snd.aemeasurable hs₂
  have hrad₁ := ae_of_ae_map measurable_fst.aemeasurable hr₁
  have hrad₂ := ae_of_ae_map measurable_snd.aemeasurable hr₂
  refine ⟨i, j, a, b, ha, hb, hi₂, (ha.comp measurable_fst).prodMk (hb.comp measurable_snd),
    joint_injective hi₁ hi₂, ?_, ?_, k, hk, ht', ?_, ?_⟩
  · filter_upwards [hsub₁] with x hx
    obtain ⟨d, hd', h1, h2⟩ := hx
    exact ⟨d, hd', fast_sub (z := x) hρ hsep hgwd hi₂ h1 h2⟩
  · filter_upwards [hsub₁, hsub₂] with x hx hy
    obtain ⟨u, hu, h1, h2⟩ := hx
    obtain ⟨v, hv, h3, h4⟩ := hy
    exact ⟨_, lt_min (lt_min hu hv) (lt_min he he'), full_sub (z := x) hρ hsep hlt hc hd
      h1 h2 h3 h4⟩
  · filter_upwards [hrad₁] with x hx
    apply fits_fast (z := x) hi₂
    rwa [neg_neg]
  · filter_upwards [hrad₁, hrad₂] with x hx hy
    apply fits_full (z := x) hχf hk ht ht'
    · rwa [neg_neg]
    · rwa [neg_neg]

/-- Variant that packages the two observations into one product name. -/
theorem exists_subordinate_fits (hT : MeasurePreserving (f.prodCongr g) μ μ)
    (he : 0 < εf) (he' : 0 < εs) (hρ : 0 < ρf) (hsep : ρf < ρs) (hlt : ρs < 1)
    (hfwd : ∀ x y, ρf * dist (f x) (f y) ≤ dist x y)
    (hgwd : ∀ x y, ρs * dist (g x) (g y) ≤ dist x y)
    (hc : ContractsPast f εf ρf) (hd : ContractsPast g εs ρs) :
    let T := f.prodCongr g
    let χf := -Real.log ρf
    let χs := -Real.log ρs
    ∃ i j : ℕ, ∃ p : X × Y → (Fin i → Bool) × (Fin j → Bool), Measurable p ∧
      Function.Injective (fun x (n : ℕ) => past T p (T^[n] x)) ∧
      LocallySubordinate μ T εf ρf (fast T p Prod.snd) ∧
      LocallySubordinate μ T (max εf εs) ρs (past T p) ∧
      ∃ k : ℕ → ℕ, (∀ n, k n ≤ n) ∧
      Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 (χs / χf)) ∧
      (∀ᵐ x ∂μ, Fits (fast T p Prod.snd) x
        (fun n => {y | fast T p Prod.snd (T^[n] y) = fast T p Prod.snd (T^[n] x)}) χf) ∧
      (∀ᵐ x ∂μ, Fits (past T p) x (fun n => rect T p Prod.snd x (k n) n) χs) := by
  obtain ⟨i, j, a, b, _, _, _, h⟩ :=
    exists_pair_fits hT he he' hρ hsep hlt hfwd hgwd hc hd
  exact ⟨i, j, Prod.map a b, h⟩

end Construction
end InvariantGraphs.ProductGeometry
