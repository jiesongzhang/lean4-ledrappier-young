import ConditionalDimension
import Mathlib.Probability.Kernel.CondDistrib

/-!
# Transverse conditional dimension for two-speed joinings

Inside a full plaque, the slow coordinate is a label for the fast plaques.
To measure its distribution, retain the full past and observe only the
slow future. The rectangle theorem at zero fast horizon gives the entropy
of this observation. Replacing the fast coordinate by that of the centre
transfers the existing metric inclusions to the quotient. This computes
the exact dimension of the pushforward of the full conditional law even
when the two coordinates of the joining are dependent.
-/

open MeasureTheory ProbabilityTheory Filter Metric Set ErgodicTheory.Entropy
open SmoothDynamics.Subordinate SmoothDynamics.TwoSpeed SmoothDynamics.LocalDimension
open SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalTower
open SmoothDynamics.GrowthTransport SmoothDynamics.EntropyDimension
open SmoothDynamicsErgodic InvariantGraphs.PartitionBridge InvariantGraphs.ProductGeometry
open scoped Topology

namespace InvariantGraphs.LedrappierYoung

/-- A measurable map of standard Borel spaces transfers any almost-sure
property of its values to the pushforward. The predicate need not be Borel. -/
theorem ae_map_of_standard {Z Y : Type} [MeasurableSpace Z] [StandardBorelSpace Z]
    [MeasurableSpace Y] [StandardBorelSpace Y] {ν : Measure Z} [IsProbabilityMeasure ν]
    {π : Z → Y} (hπ : Measurable π) {p : Y → Prop} (h : ∀ᵐ z ∂ν, p (π z)) :
    ∀ᵐ y ∂ν.map π, p y := by
  obtain ⟨z, _⟩ := (ae_of_all ν fun _ => True.intro).exists
  let _ : Nonempty Z := ⟨z⟩
  have emb : MeasurableEmbedding (fun x => (π x, x)) :=
    (hπ.prodMk measurable_id).measurableEmbedding (fun _ _ he => congrArg Prod.snd he)
  have hgraph : ∀ᵐ w ∂(ν.map π) ⊗ₘ condDistrib id π ν, p w.1 := by
    rw [compProd_map_condDistrib hπ.aemeasurable aemeasurable_id]
    exact emb.ae_map_iff.mpr h
  filter_upwards [Measure.ae_ae_of_ae_compProd hgraph] with y hy
  exact hy.exists.choose_spec

/-- Local dimension at projected centres gives exact dimensionality of
almost every projected conditional law. This holds for any Borel map
into a complete separable metric space, independently of the dynamics. -/
theorem exact_map_on_plaques {Z Y A : Type} [MeasurableSpace Z] [StandardBorelSpace Z]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    [StandardBorelSpace Y] [MeasurableSpace A] [MeasurableEq A]
    {μ : Measure Z} [IsProbabilityMeasure μ] {a : Z → A} {π : Z → Y} {d : ℝ}
    (ha : Measurable a) (hπ : Measurable π)
    (h : ∀ᵐ x ∂μ, HasLocalDimension ((law μ a x).map π) (π x) d) :
    ∀ᵐ x ∂μ, Exact ((law μ a x).map π) d := by
  filter_upwards [ae_ae_condExpKernel ha.comap_le h, ae_same_label (μ := μ) ha] with x hx he
  have hlocal : ∀ᵐ y ∂(law μ a x).map π, HasLocalDimension ((law μ a x).map π) y d := by
    apply ae_map_of_standard hπ
    filter_upwards [hx, he] with z hz heq
    rwa [← law_eq_of_label_eq (μ := μ) heq]
  have : IsProbabilityMeasure ((law μ a x).map π) :=
    (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).mpr inferInstance
  exact ⟨hlocal, dimensions_of_exact hlocal⟩

section Rectangles
variable {X Y I J : Type} [MetricSpace X] [MetricSpace Y]
    {f : X ≃ X} {g : Y ≃ Y} {a : X → I} {b : Y → J} {z : X × Y}
    {k : ℕ → ℕ} {χ : ℝ}

/-- Keeping the centre's fast coordinate realizes the slow displacement
isometrically inside the full plaque. Thus the same radii used for mixed
rectangles control the zero-fast-horizon rectangle in the quotient. -/
theorem slow_inclusions (hk : ∀ n, k n ≤ n)
    (hf : Fits (past (f.prodCongr g) (Prod.map a b)) z
      (fun n => rect (f.prodCongr g) (Prod.map a b) Prod.snd z (k n) n) χ) :
    let T := f.prodCongr g
    let p := Prod.map a b
    ∃ r s : ℕ → ℝ, HasRate r (-χ) ∧ HasRate s (-χ) ∧
      ∀ᶠ n in atTop, ∀ w : X × Y, past T p w = past T p z →
        (w.2 ∈ ball z.2 (r n) → w ∈ rect T p Prod.snd z 0 n) ∧
        (w ∈ rect T p Prod.snd z 0 n → w.2 ∈ ball z.2 (s n)) := by
  obtain ⟨r, s, hr, hs, h⟩ := hf
  refine ⟨r, s, hr, hs, ?_⟩
  filter_upwards [h, hr.1] with n hn hrn
  intro w hw
  obtain ⟨hx, hy⟩ := joint_iff.mp hw
  let v := (z.1, w.2)
  have hv : past (f.prodCongr g) (Prod.map a b) v = past (f.prodCongr g) (Prod.map a b) z :=
    joint_iff.mpr ⟨rfl, hy⟩
  constructor
  · intro hball
    have hnear : v ∈ ball z (r n) := by
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa only [v, dist_self] using hrn, mem_ball.mp hball⟩
    have hm := (rect_iff (hk n)).mp (hn.2.1 ⟨hnear, hv⟩)
    exact (rect_iff (Nat.zero_le n)).mpr ⟨hx, hm.2⟩
  · intro hmem
    have hslow := ((rect_iff (Nat.zero_le n)).mp hmem).2
    have hnear : v ∈ ball z (s n) :=
      hn.2.2 ⟨(rect_iff (hk n)).mpr ⟨rfl, hslow⟩, hv⟩
    rw [mem_ball, Prod.dist_eq, max_lt_iff] at hnear
    exact mem_ball.mpr hnear.2

end Rectangles

section Dimension
variable {X Y I J : Type} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    [BorelSpace Y] [MeasurableSpace I] [StandardBorelSpace I] [Fintype I]
    [MeasurableSpace J] [StandardBorelSpace J] [Fintype J]
    {f : X ≃ X} {g : Y ≃ Y} {a : X → I} {b : Y → J}
    {k : ℕ → ℕ} {χ : ℝ} {μ : Measure (X × Y)} [IsProbabilityMeasure μ]

/-- The slow projection of a full conditional law has local dimension
equal to the difference of the two one-step entropies divided by the
slow exponent. The mixed rectangles may use any admissible horizons. -/
theorem transverse_local (ht : Ergodic (f.prodCongr g) μ)
    (hi : Measurable (f.prodCongr g).symm) (hp : Measurable (Prod.map a b))
    (hχ : 0 < χ) (hk : ∀ n, k n ≤ n)
    (hf : ∀ᵐ z ∂μ, Fits (past (f.prodCongr g) (Prod.map a b)) z
      (fun n => rect (f.prodCongr g) (Prod.map a b) Prod.snd z (k n) n) χ) :
    let T := f.prodCongr g
    let p := Prod.map a b
    let h := cost μ (pastAlg T p) (hp.comp ht.measurable)
    let c := cost μ (fastAlg T p Prod.snd) (hp.comp ht.measurable)
    ∀ᵐ z ∂μ, HasLocalDimension ((law μ (past T p) z).map Prod.snd) z.2 ((h - c) / χ) := by
  have hθ : Tendsto (fun n : ℕ => ((0 : ℕ) : ℝ) / n) atTop (𝓝 0) := by
    simpa only [Nat.cast_zero, zero_div] using
      (tendsto_const_nhds (x := (0 : ℝ)) (f := (atTop : Filter ℕ)))
  have hr := rectangle_rate ht hi hp measurable_snd (k := fun _ => 0) Nat.zero_le hθ
  simp only [sub_zero, one_mul] at hr
  filter_upwards [hf, hr, ae_same_label (μ := μ) (measurable_past hi hp)] with z hz hm he
  obtain ⟨r, s, hr', hs, h⟩ := slow_inclusions hk hz
  apply exponent_of_bounds (fun _ _ u => measureReal_mono (ball_subset_ball u)) hχ hr' hs hm hm
  · filter_upwards [h] with n hn
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    rw [Measure.map_apply measurable_snd measurableSet_ball]
    apply measure_mono_ae
    filter_upwards [he] with w hw using (hn w hw).2
  · filter_upwards [h] with n hn
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    rw [Measure.map_apply measurable_snd measurableSet_ball]
    apply measure_mono_ae
    filter_upwards [he] with w hw using (hn w hw).1

end Dimension

section Construction
variable {X Y : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {f : X ≃ X} {g : Y ≃ Y} {μ : Measure (X × Y)} [IsProbabilityMeasure μ]
    {ρf ρs εf εs : ℝ}

/-- **Transverse Ledrappier–Young formula for ergodic joinings.** The same
nested labels realize the two plaque dimensions and the exact dimension
of the projected full conditional law. The latter equals the increment
between the two dimensions, including when the increment is zero. -/
theorem product_transverse_labels (hT : Ergodic (f.prodCongr g) μ)
    (he : 0 < εf) (he' : 0 < εs) (hρ : 0 < ρf) (hsep : ρf < ρs) (hlt : ρs < 1)
    (hfwd : ∀ x y, ρf * dist (f x) (f y) ≤ dist x y)
    (hgwd : ∀ x y, ρs * dist (g x) (g y) ≤ dist x y)
    (hc : ContractsPast f εf ρf) (hd : ContractsPast g εs ρs) :
    ∃ F U h s, Formula μ f g εf εs ρf ρs F U h s ∧
      (∀ᵐ z ∂μ, Exact ((U.law μ z).map Prod.snd) (s / -Real.log ρs)) ∧
      (∀ z w, F.l w = F.l z ↔ U.l w = U.l z ∧ w.2 = z.2) := by
  have ht := hT.toMeasurePreserving
  have hi := GeometricBound.inverse_measurable ht.measurable
  obtain ⟨i, j, a, b, _, hb, hinjb, hp, hinj, hf, hu, k, hk, hθ, hfast, hfull⟩ :=
    exists_pair_fits ht he he' hρ hsep hlt hfwd hgwd hc hd
  let p := Prod.map a b
  let T := f.prodCongr g
  let h := pastEntropy μ ht.measurable hp
  let s := pastEntropy μ ht.measurable (measurable_snd.comp hp)
  let c := condEntropy μ (fastAlg T p Prod.snd) (symbol μ (hp.comp ht.measurable)).cells
  have heq : h = s + c := FactorSplit.past_eq_add ht hi hp measurable_snd
  have hh : h - s = c := by rw [heq, add_comm, add_sub_cancel_right]
  have hs : h - c = s := by rw [heq, add_sub_cancel_right]
  have hf' := neg_pos.mpr (Real.log_neg hρ (hsep.trans hlt))
  have hs' := neg_pos.mpr (Real.log_neg (hρ.trans hsep) hlt)
  have obs := past_observation ht.measurable hi hp MeasurableSet.univ
    (ae_of_all μ fun _ => mem_univ _) hinj.injOn
  refine ⟨fastLabel ht.measurable hi hp measurable_snd, pastLabel T hi hp, h, s,
    ⟨(Terminal.terminal_observation ht hi hp obs).1, FactorSplit.past_snd_ks ht hp hb hinjb,
      past_le_fast T p Prod.snd, ?_, obs, hf, hu, ?_⟩, ?_, ?_⟩
  · rw [hh]
    exact fast_observation ht.measurable hi hp measurable_snd hinj
  · have H := two_rate hT hi hp measurable_snd hf' hs' hk hθ hfast hfull
    change ∀ᵐ x ∂μ,
      HasLocalDimension ((fastLabel ht.measurable hi hp measurable_snd).law μ x) x
        (c / -Real.log ρf) ∧
      HasLocalDimension ((pastLabel T hi hp).law μ x) x
        (c / -Real.log ρf + (h - c) / -Real.log ρs) at H
    rw [hs] at H
    rw [hh]
    exact H
  · have H := transverse_local hT hi hp hs' hk hfull
    change ∀ᵐ z ∂μ, HasLocalDimension ((law μ (past T p) z).map Prod.snd) z.2
      ((h - c) / -Real.log ρs) at H
    rw [hs] at H
    exact exact_map_on_plaques (measurable_past hi hp) measurable_snd H
  · intro z w
    change fast T p Prod.snd w = fast T p Prod.snd z ↔
      past T p w = past T p z ∧ w.2 = z.2
    rw [fast_iff hinjb, joint_iff]
    exact ⟨fun ⟨hx, hy⟩ => ⟨⟨hx, congrArg (past g b) hy⟩, hy⟩,
      fun ⟨⟨hx, _⟩, hy⟩ => ⟨hx, hy⟩⟩

/-- The same statement with an explicit concentration conclusion for
the fast conditional measures on slices of fixed slow coordinate. -/
theorem product_transverse (hT : Ergodic (f.prodCongr g) μ)
    (he : 0 < εf) (he' : 0 < εs) (hρ : 0 < ρf) (hsep : ρf < ρs) (hlt : ρs < 1)
    (hfwd : ∀ x y, ρf * dist (f x) (f y) ≤ dist x y)
    (hgwd : ∀ x y, ρs * dist (g x) (g y) ≤ dist x y)
    (hc : ContractsPast f εf ρf) (hd : ContractsPast g εs ρs) :
    ∃ F U h s, Formula μ f g εf εs ρf ρs F U h s ∧
      (∀ᵐ z ∂μ, Exact ((U.law μ z).map Prod.snd) (s / -Real.log ρs)) ∧
      (∀ᵐ z ∂μ, ∀ᵐ w ∂F.law μ z, w.2 = z.2) := by
  obtain ⟨F, U, h, s, H, hexa, hlabels⟩ :=
    product_transverse_labels hT he he' hρ hsep hlt hfwd hgwd hc hd
  refine ⟨F, U, h, s, H, hexa, ?_⟩
  filter_upwards [ae_same_label (μ := μ) F.meas] with z hz
  filter_upwards [hz] with w hw
  exact ((hlabels z w).mp hw).2

end Construction
end InvariantGraphs.LedrappierYoung
