import LedrappierYoung.SectionCode
import SmoothDynamics.FastLeaves
import SingleRate

/-!
# Measurable fast plaques from backward orbits

On each small cell we code the closed section cut out by all the backward
distance tests. A gap at the boundary of the tube makes equality of these
sections equivalent to passing the tests. The label also remembers the
ordinary finite past. One forward refinement adds just one finite symbol,
even when the space of transverse labels is uncountable.
-/

open MeasureTheory MeasurableSpace Metric Set Filter InvariantGraphs
open SmoothDynamics.Subordinate SmoothDynamics.FastLeaves

namespace LedrappierYoung.Fast

/-- For standard Borel labels pointwise refinement implies actual inclusion
of the generated σ-algebras. Separate the images of a set and its complement. -/
theorem algebra_le {X Y Z : Type} [MeasurableSpace X] [StandardBorelSpace X]
    [mY : MeasurableSpace Y] [mZ : MeasurableSpace Z] [StandardBorelSpace Z]
    {f : X → Y} {g : X → Z} (hf : Measurable f) (hg : Measurable g)
    (h : ∀ x y, g x = g y → f x = f y) : mY.comap f ≤ mZ.comap g := by
  let := upgradeStandardBorel Z
  rintro _ ⟨s, hs, rfl⟩
  have hd : Disjoint (g '' (f ⁻¹' s)) (g '' (f ⁻¹' s)ᶜ) := by
    apply disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    exact hy (show f y ∈ s from (h y x he).symm ▸ (show f x ∈ s from hx))
  obtain ⟨u, hu, hu', hm⟩ := ((hf hs).analyticSet_image hg).measurablySeparable
    ((hf hs).compl.analyticSet_image hg) hd
  refine ⟨u, hm, Set.ext fun x => ⟨fun hx => ?_, fun hx => hu (mem_image_of_mem _ hx)⟩⟩
  by_contra hno
  exact disjoint_left.mp hu' (mem_image_of_mem g hno) hx

variable {X : Type} [MetricSpace X] {T : X ≃ X} {ε ρ D : ℝ} {x y : X}

/-- A closed backward tube at speed ρ. -/
def Tube (T : X ≃ X) (ρ D : ℝ) (x y : X) : Prop :=
  ∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] y) ≤ D * ρ ^ n

/-- The buffer accommodates both a triangle inequality and a shift by one
time step. The hypothesis concerns nearby points in a fixed local tube. -/
def Gap (T : X ≃ X) (ε ρ D : ℝ) : Prop :=
  ∀ x y, dist x y ≤ ε → Tube T ρ (2 * D / ρ) x y → Tube T ρ D x y

theorem Tube.symm (h : Tube T ρ D x y) : Tube T ρ D y x :=
  fun n => (dist_comm _ _).trans_le (h n)

theorem Tube.mono {σ : ℝ} (h : Tube T ρ D x y) (hd : 0 ≤ D) (hr : 0 ≤ ρ) (he : ρ ≤ σ) :
    Tube T σ D x y :=
  fun n => (h n).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr he n) hd)

theorem Tube.back (h : Tube T ρ D (T x) (T y)) (hd : 0 ≤ D) (hr : 0 ≤ ρ) (hlt : ρ ≤ 1) :
    Tube T ρ D x y := by
  intro n
  have hh := h (n+1)
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
    T.symm_apply_apply, T.symm_apply_apply, pow_succ, ← mul_assoc] at hh
  exact hh.trans (mul_le_of_le_one_right (by positivity) hlt)

theorem Tube.forward (h : Tube T ρ D x y) (hg : Gap T ε ρ D)
    (hd : ε ≤ D) (he : 0 < ε) (hr : 0 < ρ) (hlt : ρ ≤ 1) (ht : dist (T x) (T y) ≤ ε) :
    Tube T ρ D (T x) (T y) := by
  apply hg _ _ ht
  rintro (_ | n)
  · rw [pow_zero, mul_one, Function.iterate_zero_apply, Function.iterate_zero_apply]
    apply ht.trans
    exact (le_div_iff₀ hr).mpr ((mul_le_of_le_one_right he.le hlt).trans (by linarith))
  · rw [Function.iterate_succ_apply, Function.iterate_succ_apply, T.symm_apply_apply,
      T.symm_apply_apply, pow_succ, mul_left_comm (2 * D / ρ), div_mul_cancel₀ _ hr.ne']
    apply (h n).trans
    have hd' := he.trans_le hd
    nlinarith [mul_pos hd' (pow_pos hr n)]

theorem Tube.mem_leaf {τ : ℝ} (h : Tube T ρ D x y) (hd : 0 ≤ D) (hr : 0 < ρ)
    (hτ : τ < -Real.log ρ) : y ∈ leaf T τ x := by
  apply mem_iff_exp_bound.mpr
  refine ⟨_, hτ, D, hd, Eventually.of_forall fun n => ?_⟩
  rw [neg_neg, mul_comm (Real.log ρ), Real.exp_nat_mul, Real.exp_log hr]
  exact h n

theorem tube_closed (hi : Continuous T.symm) :
    IsClosed {p : X × X | Tube T ρ D p.1 p.2} := by
  unfold Tube
  simp only [ofPred_forall]
  exact isClosed_iInter fun n => isClosed_le (((hi.iterate n).comp continuous_fst).dist
    ((hi.iterate n).comp continuous_snd)) continuous_const

variable {I : Type} [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [mI : MeasurableSpace I] [StandardBorelSpace I] [Fintype I] {a : X → I} {L : Label X}

/-- No transverse coordinate is supplied. Equality of labels means equality
of the ordinary past and membership in the same fast tube. -/
def Codes (T : X ≃ X) (a : X → I) (ρ D : ℝ) (L : Label X) : Prop :=
  ∀ x y, L.l x = L.l y ↔ past T a x = past T a y ∧ Tube T ρ D x y

theorem exists_codes (hi : Continuous T.symm) (ha : Measurable a)
    (hf : ∀ x y, a x = a y → dist x y < ε) (he : 0 < ε) (hd : ε ≤ D)
    (hr : 0 < ρ) (hlt : ρ ≤ 1) (hg : Gap T ε ρ D) :
    ∃ L : Label X, Codes T a ρ D L := by
  classical
  let K (i : I) := closure (a ⁻¹' {i})
  let R (i : I) := {p : X × X | Tube T ρ D p.1 p.2 ∧ p.2 ∈ K i}
  have hR (i : I) : IsClosed (R i) :=
    (tube_closed hi).inter (isClosed_closure.preimage continuous_snd)
  choose c hc ce using fun i => LedrappierYoung.exists_section_code (hR i)
  let b (x : X) (i : I) := if a x = i then c i x else fun _ => false
  have hb : Measurable b := measurable_pi_iff.mpr fun i =>
    Measurable.ite (ha (measurableSet_singleton i)) (hc i) measurable_const
  let l := fun x => (past T a x, b x)
  have hm : Measurable l := (measurable_past hi.measurable ha).prodMk hb
  have hD := he.trans_le hd
  have hs (x y : X) (heq : a x = a y) (hxy : Tube T ρ D x y) :
      {z | (x, z) ∈ R (a x)} ⊆ {z | (y, z) ∈ R (a x)} := by
    rintro z ⟨hxz, hz⟩
    refine ⟨hg _ _ ?_ ?_, hz⟩
    · have hsub : a ⁻¹' {a x} ⊆ closedBall y ε := fun t ht =>
        (hf t y ((show a t = a x from ht).trans heq)).le
      rw [dist_comm]
      exact mem_closedBall.mp (closure_minimal hsub isClosed_closedBall hz)
    · intro n
      apply (dist_triangle _ (T.symm^[n] x) _).trans
      apply (add_le_add (hxy.symm n) (hxz n)).trans
      rw [← add_mul, ← two_mul]
      exact mul_le_mul_of_nonneg_right
        ((le_div_iff₀ hr).mpr (mul_le_of_le_one_right (by positivity) hlt)) (pow_pos hr n).le
  refine ⟨⟨_, _, inferInstance, l, hm⟩, fun x y => ?_⟩
  change (past T a x, b x) = (past T a y, b y) ↔ _
  rw [Prod.mk.injEq]
  refine and_congr_right fun hp => ?_
  have heq : a x = a y := congrFun hp 0
  constructor
  · intro h
    have h' : c (a x) x = c (a x) y := by
      simpa [b, ← heq] using congrFun h (a x)
    have hy : (y,y) ∈ R (a x) :=
      ⟨fun n => by simp only [dist_self]; positivity, subset_closure heq.symm⟩
    have hz : y ∈ {z | (x,z) ∈ R (a x)} := by rw [(ce _ _ _).mp h']; exact hy
    exact hz.1
  · intro h
    have hs' := hs y x heq.symm h.symm
    rw [← heq] at hs'
    have hh := (ce _ _ _).mpr ((hs x y heq h).antisymm hs')
    funext i
    by_cases hx : a x = i
    · subst i; simpa [b, ← heq] using hh
    · simp [b, ← heq, hx]


namespace Codes

omit [CompactSpace X] [BorelSpace X] [StandardBorelSpace I] [Fintype I] mI in
theorem step (H : Codes T a ρ D L) (hf : ∀ x y, a x = a y → dist x y < ε)
    (he : 0 < ε) (hd : ε ≤ D) (hr : 0 < ρ) (hlt : ρ ≤ 1) (hg : Gap T ε ρ D)
    (x y : X) : L.l (T x) = L.l (T y) ↔ a (T x) = a (T y) ∧ L.l x = L.l y := by
  rw [H, H]
  constructor
  · rintro ⟨hp, hb⟩
    exact ⟨congrFun hp 0, funext fun n => by simpa only [past_succ] using congrFun hp (n+1),
      hb.back (he.trans_le hd).le hr.le hlt⟩
  · rintro ⟨ha, hp, hb⟩
    refine ⟨funext ?_, hb.forward hg hd he hr hlt (hf _ _ ha).le⟩
    rintro (_ | n)
    · exact ha
    · simpa only [past_succ] using congrFun hp n

omit [Fintype I] in
theorem refinement (H : Codes T a ρ D L) (hT : Measurable T) (ha : Measurable a)
    (hf : ∀ x y, a x = a y → dist x y < ε) (he : 0 < ε)
    (hd : ε ≤ D) (hr : 0 < ρ) (hlt : ρ ≤ 1) (hg : Gap T ε ρ D) :
    L.alg.comap T = mI.comap (a ∘ T) ⊔ L.alg := by
  have hm := (ha.comp hT).prodMk L.meas
  have hm' := L.meas.comp hT
  rw [Label.alg, comap_comp, ← comap_prodMk]
  have hiff (x y : X) := H.step hf he hd hr hlt hg x y
  exact le_antisymm
    (algebra_le hm' hm fun x y heq => (hiff x y).mpr (Prod.mk.inj heq))
    (algebra_le hm hm' fun x y heq => Prod.ext ((hiff x y).mp heq).1 ((hiff x y).mp heq).2)

omit [StandardBorelSpace I] [Fintype I] mI in
theorem nested {σ : ℝ} {M : Label X} (H : Codes T a ρ D L) (J : Codes T a σ D M)
    (hd : 0 ≤ D) (hr : 0 ≤ ρ) (hs : ρ ≤ σ) : M.alg ≤ L.alg := by
  apply algebra_le M.meas L.meas
  intro x y hxy
  obtain ⟨hp, hb⟩ := (H x y).mp hxy
  exact (J x y).mpr ⟨hp, hb.mono hd hr hs⟩

omit [CompactSpace X] [BorelSpace X] [StandardBorelSpace I] [Fintype I] mI in
theorem separates (H : Codes T a ρ D L) (hr : 0 ≤ ρ) (hlt : ρ < 1) :
    Function.Injective (fun x (n : ℕ) => L.l (T^[n] x)) := by
  intro x y he
  apply dist_le_zero.mp
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hlt).const_mul D
  rw [mul_zero] at lim
  refine ge_of_tendsto' lim fun n => ?_
  have hb := ((H _ _).mp (congrFun he n)).2 n
  have hi : Function.LeftInverse T.symm T := T.symm_apply_apply
  rwa [hi.iterate n, hi.iterate n] at hb

omit [Fintype I] in
theorem terminal (H : Codes T a ρ D L) (hi : Measurable T.symm) (ha : Measurable a)
    (hf : ∀ x y, a x = a y → dist x y < ε)
    (hc : ∀ x y, (∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] y) < ε) → Tube T ρ D x y) :
    L.alg = pastAlg T a := by
  have hm := measurable_past hi ha
  apply le_antisymm _ (algebra_le hm L.meas fun x y h => ((H x y).mp h).1)
  apply algebra_le L.meas hm
  intro x y h
  exact (H x y).mpr ⟨h, hc x y (fun k => hf _ _ (congrFun h k))⟩

variable {μ : Measure X} [IsProbabilityMeasure μ]

/-- A full one-step entropy formula with a common finite alphabet. -/
theorem observation (H : Codes T a ρ D L) (hT : Measurable T) (ha : Measurable a)
    (hf : ∀ x y, a x = a y → dist x y < ε) (he : 0 < ε)
    (hd : ε ≤ D) (hr : 0 < ρ) (hlt : ρ < 1) (hg : Gap T ε ρ D) :
    ObservationData μ T L
      (ErgodicTheory.Entropy.condEntropy μ L.alg (PartitionBridge.symbol μ (ha.comp hT)).cells) := by
  have h := H.refinement hT ha hf he hd hr hlt.le hg
  refine ⟨h.symm ▸ le_sup_right, generating_of_injOn hT L.meas MeasurableSet.univ
    (ae_of_all _ fun _ => mem_univ _) (H.separates hr.le hlt).injOn, ?_⟩
  apply PartitionBridge.step_of_partition L.le
  · rw [h, PartitionBridge.symbol_alg]
    exact le_sup_left
  · rw [h, PartitionBridge.symbol_alg]
    exact le_eventuallyMeasurableSpace

end Codes

/-- The neighborhood is measured using the supremum of the weighted
backward distances. Its inclusion and the outer tube bound are pointwise. -/
def Subordinate (μ : Measure X) (T : X ≃ X) (ρ D : ℝ) (L : Label X) : Prop :=
  ∀ᵐ x ∂μ, ∃ r : ℝ, 0 < r ∧
    (∀ y, Tube T ρ r x y → L.l x = L.l y) ∧
    (∀ y, L.l x = L.l y → Tube T ρ D x y ∧ ∀ τ < -Real.log ρ, y ∈ leaf T τ x)

omit [CompactSpace X] [BorelSpace X] [StandardBorelSpace I] [Fintype I] mI in
theorem Codes.subordinate {μ : Measure X} {σ : ℝ} (H : Codes T a ρ D L)
    (hd : 0 < D) (hr : 0 < ρ) (hs : ρ ≤ σ)
    (hclear : ∀ᵐ x ∂μ, ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) (y : X),
      dist (T.symm^[n] x) y < δ * σ ^ n → a (T.symm^[n] x) = a y) :
    Subordinate μ T ρ D L := by
  filter_upwards [hclear] with x hx
  obtain ⟨δ, hδ, hb⟩ := hx
  refine ⟨min D (δ / 2), lt_min hd (half_pos hδ), fun y hy => (H _ _).mpr ⟨?_, ?_⟩,
    fun y h => ⟨((H _ _).mp h).2, fun _ ht => ((H _ _).mp h).2.mem_leaf hd.le hr ht⟩⟩
  · apply funext
    intro n
    apply hb n
    exact (hy n).trans_lt (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos
      ((min_le_right D _).trans_lt (half_lt_self hδ))
      (pow_le_pow_left₀ hr.le hs n) (lt_min hd (half_pos hδ)).le (pow_pos (hr.trans_le hs) n))
  · exact fun n => (hy n).trans (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (pow_pos hr n).le)

end LedrappierYoung.Fast
