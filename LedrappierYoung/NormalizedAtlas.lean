import LedrappierYoung.ReferenceCharts

/-!
# Coverage, overlap and distortion in the normalized charts

A reference orbit can serve any measurable set of centres satisfying
the raw tracking inequalities. No overlap of images has to be supplied.
-/

open MeasureTheory Metric Set

namespace LedrappierYoung

variable {X S W V : Type} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup S] [NormedAddCommGroup W] [NormedAddCommGroup V]
    [NormedSpace ℝ S] [NormedSpace ℝ W] [NormedSpace ℝ V]
    {T : X ≃ X} {U Y : Set X} {A P : X → S ≃L[ℝ] S}
    {D Q : X → W ≃L[ℝ] W} {H R : X → V ≃L[ℝ] V} {J r : X → ℝ}
    {c b σ ξ χ l ν δ η ε α K M : ℝ}

local notation "E" => S × W × V
variable {d : X → Set X} {p : X → X → S × W × V} {f : X → S × W × V → S × W × V} {z : X → X} {Z : Set X}
    {u v w : ℝ}
variable [MetricSpace X] [MeasurableSpace S] [MeasurableSpace W] [MeasurableSpace V]
    [BorelSpace S] [BorelSpace W] [BorelSpace V] {C : X → ℝ} {B θ g : ℝ}
    {pairs : X → X → Prop}

omit [MetricSpace X] [MeasurableSpace S] [MeasurableSpace W] [MeasurableSpace V]
    [BorelSpace S] [BorelSpace W] [BorelSpace V] in
private theorem normalized_unit (L : RegularScale μ T Y J r M α ε η)
    (hP : NormalBlock T Y A P J r c u) (hQ : NormalBlock T Y D Q J r (-χ) v)
    (hR : NormalBlock T Y H R J r b w) {x} (hx : x ∈ Y) {a : E}
    (ha : ‖a‖ ≤ (r x)^2 / 4) : ‖jointFrame P Q R x a‖ ≤ 1 := by
  have hr := L.pos x
  have hb := prodCongr3_norm_le (hP.bound x hx) (hQ.bound x hx) (hR.bound x hx)
  refine ((jointFrame P Q R x).toContinuousLinearMap.le_opNorm a).trans
    ((mul_le_mul hb ha (norm_nonneg _) ((norm_nonneg _).trans hb)).trans ?_)
  rw [show 4 / r x * J x * (r x ^ 2 / 4) = J x * r x by field_simp]
  exact L.cost x hx

omit [MetricSpace X] [BorelSpace W] [BorelSpace V] in
private theorem inv_pair (hD : Measurable fun a : X × W => (D a.1).symm a.2)
    (hH : Measurable fun a : X × V => (H a.1).symm a.2) (hz : Measurable z) :
    Measurable fun a : X × W × V =>
      ((D (z a.1)).symm.prodCongr (H (z a.1)).symm).toContinuousLinearMap a.2 := by
  have hz' : Measurable fun a : X × W × V => z a.1 := hz.comp measurable_fst
  have h₁ : Measurable fun a : X × W × V => (D (z a.1)).symm a.2.1 :=
    hD.comp (hz'.prodMk measurable_snd.fst)
  have h₂ : Measurable fun a : X × W × V => (H (z a.1)).symm a.2.2 :=
    hH.comp (hz'.prodMk measurable_snd.snd)
  exact h₁.prodMk h₂

theorem RawCharts.atlas (G : RawCharts T U d p f D H C B θ)
    (hY : Y ⊆ U) (L : RegularScale μ T Y J r M α ε η)
    (hP : NormalBlock T Y A P J r c u) (hQ : NormalBlock T Y D Q J r (-χ) v)
    (hR : NormalBlock T Y H R J r b w) (hη : 0 ≤ η) (hg : 0 ≤ g)
    (hZ : MeasurableSet Z) (hm : Measurable z) (hz : MapsTo z Z Y)
    (ht : ∀ x ∈ Z, Follows T d p r (z x) x)
    (hs : ∀ x ∈ Z, ∀ y ∈ Z, pairs x y → z x = z y) :
    (normalChart T z d p f D H P Q R).Atlas T Z pairs g (2*η+θ) B
      (fun x => 4 / r (z x)^2 * C (z x)) := by
  let W₀ := jointFrame P Q R
  let y := fun x n => T.symm^[n] (z x)
  have hmy (n) : Measurable fun x => y x n := (G.past.iterate n).comp hm
  have hy (x) (hx : x ∈ Z) (n) : y x n ∈ Y := L.mem (hz hx) n
  have h₀ (x) (hx : x ∈ Z) (n) :
      ‖W₀ (y x n) (p (y x n) (T.symm^[n] x))‖ ≤ 1 :=
    normalized_unit L hP hQ hR (hy x hx n) (ht x hx n).2
  have hI (a) (ha : a ∈ Y) : ‖(W₀ a).symm.toContinuousLinearMap‖ ≤ 1 / 4 :=
    (prodCongr3_symm_norm_le (hP.inverse _ ha) (hQ.inverse _ ha) (hR.inverse _ ha)).trans
      (div_le_div_of_nonneg_right (L.small a) (by norm_num))
  obtain ⟨hread, hwrite⟩ := joint_measurable hP hQ hR
  refine ⟨hZ, ?_, ?_, ?_, ?_, G.size, ?_, fun x hx => h₀ x hx 0, ?_, ?_,
    fun _ _ _ _ h => h.2, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact hread.comp ((hmy n).prodMk (G.coord.comp ((hmy n).prodMk (G.past.iterate n))))
  · intro n
    have h : Measurable (fun a : X × E => y a.1 n) := (hmy n).comp measurable_fst
    exact hread.comp ((G.past.comp h).prodMk (G.maps.comp
      (h.prodMk (hwrite.comp (h.prodMk measurable_snd)))))
  · intro n
    simp only [normalChart]
    have htest := inv_pair (z := fun a => T.symm^[n] (z a)) (D := adaptedStep T D Q) (H := adaptedStep T H R)
      (hQ.measurable_inverse G.past G.mid) (hR.measurable_inverse G.past G.slow) (hmy n)
    exact htest
  · exact ((measurable_const (a := (4:ℝ))).div ((L.measurable.comp hm).pow_const 2)).mul (G.cost.comp hm)
  · intro x
    refine (G.bound _).trans (le_mul_of_one_le_left
      (zero_le_one.trans (G.size.trans (G.bound _))) ?_)
    have hr := L.pos (z x)
    rw [le_div_iff₀ (by positivity)]
    nlinarith [L.small (z x)]
  · intro x hx a ha h
    simp only [normalChart, hs x hx a ha h]
  · intro x hx n
    refine ⟨(ht x hx n).1, mem_closedBall.mpr ?_⟩
    rw [dist_zero_right]
    exact (h₀ x hx n).trans (by norm_num)
  · intro x hx n a ha
    have hdist : dist a (W₀ (y x n) (p (y x n) (T.symm^[n] x))) ≤ scale (-g) n :=
      mem_closedBall.mp ha
    have hrad : scale (-g) n ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (neg_nonpos.mpr hg))
    have ha' : ‖a‖ ≤ 4 := by
      have hh := norm_le_norm_sub_add a (W₀ (y x n) (p (y x n) (T.symm^[n] x)))
      rw [dist_eq_norm] at hdist
      linarith only [hdist, hrad, hh, h₀ x hx n]
    have hi : (W₀ (y x n)).symm a ∈ closedBall (0 : E) 1 := by
      rw [mem_closedBall, dist_zero_right]
      exact ((W₀ _).symm.toContinuousLinearMap.le_opNorm a).trans
        ((mul_le_mul (hI _ (hy x hx n)) ha' (norm_nonneg _) (by norm_num)).trans (by norm_num))
    obtain ⟨q, hq, he⟩ := G.covers _ (hY (hy x hx n)) hi
    have he' : W₀ (y x n) (p (y x n) q) = a := by rw [he, ContinuousLinearEquiv.apply_symm_apply]
    refine ⟨q, ⟨hq, mem_closedBall.mpr ?_⟩, he'⟩
    change dist (W₀ (y x n) (p (y x n) q)) 0 ≤ 4
    rwa [he', dist_zero_right]
  · intro x hx a ha h n e he _
    simpa only [normalChart, hs x hx a ha h] using he
  · intro x hx n a ha e he
    have hn : y x (n+1) = T.symm (y x n) := Function.iterate_succ_apply' _ _ _
    change W₀ (T.symm (y x n)) (f (y x n) ((W₀ (y x n)).symm
      (W₀ (y x n) (p (y x n) a)))) = W₀ (y x (n+1)) (p (y x (n+1)) e) ↔ _
    have he' : e ∈ d (y x (n+1)) := he.1
    rw [hn] at he' ⊢
    rw [ContinuousLinearEquiv.symm_apply_apply, (W₀ _).injective.eq_iff]
    exact G.step _ (hY (hy x hx n)) _ ha.1 _ he'
  · intro x hx n a ha e he
    have hb := prodCongr3_norm_le (hP.bound _ (hy x hx n)) (hQ.bound _ (hy x hx n))
      (hR.bound _ (hy x hx n))
    have hlo := hb.trans (L.distortion (hz hx) n)
    have hdist := G.read _ (hY (hz hx)) n _ ha.1 _ he.1
    let u₁ := p (y x n) a
    let u₂ := p (y x n) e
    have hn : dist (W₀ (y x n) u₁) (W₀ (y x n) u₂) ≤
        ‖(W₀ (y x n)).toContinuousLinearMap‖ * dist u₁ u₂ := by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      exact ContinuousLinearMap.le_opNorm _ _
    refine hn.trans ((mul_le_mul hlo hdist dist_nonneg ((norm_nonneg _).trans hlo)).trans_eq ?_)
    simp only [scale, mul_add, Real.exp_add]
    ring
  · intro x hx n a ha e he
    refine (G.write _ (hY (hy x hx n)) _ ha.1 _ he.1).trans ?_
    have hl : 1 ≤ scale (2*η+θ) n := Real.one_le_exp_iff.mpr
      (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (by positivity) G.loss))
    refine mul_le_mul (le_mul_of_one_le_right (zero_le_one.trans G.size) hl) ?_
      dist_nonneg (mul_nonneg (zero_le_one.trans G.size) (scale_pos _ _).le)
    let u₁ := p (y x n) a
    let u₂ := p (y x n) e
    change dist u₁ u₂ ≤ dist (W₀ (y x n) u₁) (W₀ (y x n) u₂)
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    have h := ((W₀ (y x n)).symm.toContinuousLinearMap.le_opNorm (W₀ (y x n) (u₁-u₂))).trans
      (mul_le_of_le_one_left (norm_nonneg _) ((hI _ (hy x hx n)).trans (by norm_num)))
    simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] using h

end LedrappierYoung
