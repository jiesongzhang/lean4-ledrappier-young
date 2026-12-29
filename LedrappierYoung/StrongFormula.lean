import LedrappierYoung.StrongPartition
import LedrappierYoung.SmoothFormula
import LedrappierYoung.OverlapEntropy

/-!
# Ledrappier–Young for independently chosen subordinate partitions

Each direction has its own spectrum and flag. The reference flag is
subordinate, and all other subordinate labels give the same conditional
dimensions. For increasing labels the partial entropy is intrinsic too.
-/

noncomputable section

open MeasureTheory ProbabilityTheory ErgodicTheory ErgodicTheory.Entropy Bundle Manifold Set Filter
open InvariantGraphs InvariantGraphs.LedrappierYoung SmoothDynamics.Frame
open scoped Matrix.Norms.L2Operator

namespace LedrappierYoung

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," X ")" => (fun x : X => TangentSpace I(d) x)

section
variable {d k q : ℕ} {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [ChartedSpace V(d) X] [IsManifold I(d) 1 X] [RiemannianBundle TX(d,X)]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X}
    {U : Set X} {lam : Fin k → ℝ} {W : ∀ x : X, Fin k → Submodule ℝ (TangentSpace I(d) x)}
    {L : ℕ → Label X} {δ : ℕ → ℝ} {i : Fin k} {Q : Label X}

omit [IsManifold I(d) 1 X] [RiemannianBundle TX(d,X)] in
/-- For partial entropy even local leaf containment suffices. In
particular we do not need to assume that the new label generates. -/
theorem UnstableFlag.leaf_partial (H : UnstableFlag μ T U lam W q L δ)
    (ht : MeasurePreserving T μ μ) (hi : 0 < lam i)
    (hQ : LeafPartition μ T.toEquiv (lam i) Q) (hinc : Q.alg ≤ MeasurableSpace.comap T Q.alg) :
    PartialEntropy.value Q.alg μ T = flagEntropy μ T.toEquiv L (i.val+1) := by
  have hfin : ksEntropy μ T ≠ ⊤ := by rw [← H.endpoint]; exact EReal.coe_ne_top _
  have ho := H.observations (i.val+1) (Nat.succ_pos _) ((H.positive i).mp hi)
  have hL := (H.intrinsic i hi).1.leafPartition
  exact oneStep_eq_of_overlap (L := Q) (M := L (i.val+1)) ht hinc ho.inc
    (PartialEntropy.oneStep_value Q.le hinc ht hfin) ho.step (hQ.positive hL) (hL.positive hQ)

/-- All of the geometric conclusions use the very same Lyapunov
spaces and levels as the entropy and dimension identities. -/
def StrongFormula (d : ℕ) {X : Type} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [CompactSpace X] [ChartedSpace V(d) X] [IsManifold I(d) 1 X]
    [RiemannianBundle TX(d,X)] (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X) : Prop :=
  ∃ (k : ℕ) (lam : Fin k → ℝ) (U : Set X)
    (W : ∀ x : X, Fin k → Submodule ℝ (TangentSpace I(d) x))
    (q : ℕ) (L : ℕ → Label X) (δ : ℕ → ℝ),
    TangentSpectrum μ T U lam W ∧ UnstableFlag μ T U lam W q L δ ∧
    ∃ Y : Set X, MeasurableSet Y ∧ (∀ᵐ x ∂μ, x ∈ Y) ∧ Y ⊆ U ∧ (∀ x, T x ∈ Y ↔ x ∈ Y) ∧
      ∀ i, 0 < lam i →
        let F := fun y => ⨆ l ∈ Finset.Iic i, W y l
        (∀ x ∈ Y, LeafGeometry T.toEquiv lam i F x ∧
          SmoothAtom T.toEquiv Y (L (i.val+1)) (lam i) F x) ∧
        StronglySubordinate μ T.toEquiv lam i F (L (i.val+1)) ∧
        ∀ Q : Label X, StronglySubordinate μ T.toEquiv lam i F Q →
          (∀ᵐ x ∂μ, Exact (Q.law μ x) (δ (i.val+1))) ∧
          (Q.alg ≤ MeasurableSpace.comap T Q.alg →
            PartialEntropy.value Q.alg μ T = flagEntropy μ T.toEquiv L (i.val+1))

theorem StrongFormula.smooth (h : StrongFormula d μ T) : SmoothFormula d μ T := by
  obtain ⟨k, lam, U, W, q, L, δ, S, H, Y, hm, hy, hu, hI, h⟩ := h
  exact ⟨k, lam, U, W, q, L, δ, S, H, Y, hm, hy, hu, hI, fun x hx i hi => ((h i hi).1 x hx).2⟩

variable [IsContinuousRiemannianBundle V(d) TX(d,X)] [IsRiemannianManifold I(d) X]

theorem strong_formula (ht : Ergodic T μ) (hf : ContMDiff I(d) I(d) 1 T)
    (hi : ContMDiff I(d) I(d) 1 T.symm) {α : ℝ} (hh : ChartHolder d T α) :
    StrongFormula d μ T := by
  obtain ⟨a, O, B, P⟩ := choose_metric_patches (d := d) (X := X)
  obtain ⟨k, lam, E, rank, U, R⟩ := derivative_splitting a ht hf hi
  obtain ⟨q, L, δ, H⟩ := R.unstable_flag P ht hf hi hh
  obtain ⟨Z, _, hZ, hu, _, hs⟩ := R.smooth_flag P ht hf hi (hh.inverse hf hi) H
  have hg := ae_all_iff.mpr (R.leaf_geometry P ht hf hi (hh.inverse hf hi))
  obtain ⟨D, hD, hd, hgood⟩ := exists_measurable_conull_of_ae _ (hZ.and hg)
  have hp := ht.toMeasurePreserving
  obtain ⟨Y, hm, hY, hsub, hI⟩ := invariant_core (T := T.toEquiv)
    hp (hp.symm T) hD (ae_iff.mpr hd)
  have hyz : Y ⊆ Z := fun _ hx => (hgood _ (hsub hx)).1
  refine ⟨k, lam, U, _, q, L, δ, R.tangent_spectrum hf hi, H, Y, hm, hY,
    hyz.trans hu, hI, fun i hj => ?_⟩
  have hgeo := R.leaf_geometry P ht hf hi (hh.inverse hf hi) i
  obtain ⟨_, _, τ, _, hband, hlow, hhigh⟩ :=
    slower_interval (i := i) (lam := lam) (τ := lam i) fun _ h => R.strict h
  obtain ⟨b, hb, hb'⟩ := exists_between (max_lt hj hhigh)
  have hgap : InGap lam i b := by
    obtain ⟨h₀, hτ⟩ := max_lt_iff.mp hb
    refine ⟨h₀, hb', fun l hl => ?_⟩
    linarith only [hlow, hτ, (hband l (Finset.mem_Ioi.mpr hl)).2]
  have ho := H.observations (i.val+1) (Nat.succ_pos _) ((H.positive i).mp hj)
  have hL := (H.intrinsic i hj).1.stronglySubordinate (hp.symm T) hi.continuous ho.inc
    ⟨b, hgap⟩ hZ (fun x hx => hs x hx i hj)
  refine ⟨fun x hx => ⟨(hgood x (hsub hx)).2 i, (hs x (hyz hx) i hj).mono hyz⟩, hL, ?_⟩
  intro Q hQ
  have hm' := hQ.leafPartition hgeo
  exact ⟨H.leaf_exact hj hm', H.leaf_partial hp hj hm'⟩

theorem ledrappier_young_strong (ht : Ergodic T μ) (hf : ContMDiff I(d) I(d) 1 T)
    (hi : ContMDiff I(d) I(d) 1 T.symm) {α : ℝ} (hh : ChartHolder d T α) :
    StrongFormula d μ T ∧ StrongFormula d μ T.symm ∧ ksEntropy μ T.symm = ksEntropy μ T :=
  ⟨strong_formula ht hf hi hh, strong_formula (T := T.symm) (Ergodic.symm (e := T) ht)
    hi hf (hh.inverse hf hi), ksEntropy_symm (T := T) ht.toMeasurePreserving⟩

theorem ledrappier_young_strong_integrated (ht : MeasurePreserving T μ μ)
    (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    {α : ℝ} (hh : ChartHolder d T α) :
    IntegratedFormula d μ T ∧ ∀ᵐ x ∂μ,
      let ν := ergodicComponentKernel μ T x
      StrongFormula d ν T ∧ StrongFormula d ν T.symm := by
  have H : ∀ᵐ x ∂μ,
      let ν := ergodicComponentKernel μ T x
      StrongFormula d ν T ∧ StrongFormula d ν T.symm ∧ ksEntropy ν T.symm = ksEntropy ν T :=
    (ae_ergodic_ergodicComponentKernel ht).mono fun _ hx =>
      ledrappier_young_strong (T := T) hx hf hi hh
  refine ⟨integrated_of_ae_components ht (exists_uniform_entropy_bound (T := T) hf hi) ?_,
    H.mono fun _ hx => ⟨hx.1, hx.2.1⟩⟩
  exact H.mono fun _ hx => ⟨hx.1.smooth.forget, hx.2.1.smooth.forget, hx.2.2⟩

end

variable {d : ℕ} {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [ChartedSpace V(d) X] [IsManifold I(d) 2 X] [RiemannianBundle TX(d,X)]
    [IsContinuousRiemannianBundle V(d) TX(d,X)] [IsRiemannianManifold I(d) X]
    {μ : Measure X} [IsProbabilityMeasure μ]

/-- Ergodic C² theorem with subordinate partitions in both time directions. -/
theorem ledrappier_young_strong_C2 (f : Diffeomorph I(d) I(d) X X 2) (ht : Ergodic f μ) :
    let T := f.toHomeomorph.toMeasurableEquiv
    StrongFormula d μ T ∧ StrongFormula d μ T.symm ∧ ksEntropy μ T.symm = ksEntropy μ T :=
  ledrappier_young_strong (T := f.toHomeomorph.toMeasurableEquiv) ht
    (f.contMDiff.of_le one_le_two) (f.symm.contMDiff.of_le one_le_two)
    (ChartHolder.of_contMDiff f.contMDiff)

/-- Componentwise C² theorem for every invariant probability. -/
theorem ledrappier_young_strong_integrated_C2 (f : Diffeomorph I(d) I(d) X X 2)
    (ht : MeasurePreserving f μ μ) :
    let T := f.toHomeomorph.toMeasurableEquiv
    IntegratedFormula d μ T ∧ ∀ᵐ x ∂μ,
      let ν := ergodicComponentKernel μ T x
      StrongFormula d ν T ∧ StrongFormula d ν T.symm :=
  ledrappier_young_strong_integrated (T := f.toHomeomorph.toMeasurableEquiv) ht
    (f.contMDiff.of_le one_le_two) (f.symm.contMDiff.of_le one_le_two)
    (ChartHolder.of_contMDiff f.contMDiff)

end LedrappierYoung
