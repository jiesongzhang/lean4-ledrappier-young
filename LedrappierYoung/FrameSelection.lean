import LedrappierYoung.ChartDerivative
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Measurable adapted frames

Approximate a slightly dilated frame in a countable dense family of
invertible maps. A countable dense set of vectors suffices for the test.
-/

open MeasureTheory Set

namespace LedrappierYoung

variable {X E : Type} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

def IndexedFrame (F : X → E ≃L[ℝ] E) : Prop :=
  ∃ (L : ℕ → E ≃L[ℝ] E) (i : X → ℕ), Measurable i ∧ ∀ x, F x = L (i x)

theorem IndexedFrame.norm {F : X → E ≃L[ℝ] E} (h : IndexedFrame F) :
    Measurable (fun x => ‖(F x).toContinuousLinearMap‖) := by
  obtain ⟨L, i, hi, hL⟩ := h
  simp_rw [hL]
  exact (measurable_of_countable (fun n => ‖(L n).toContinuousLinearMap‖)).comp hi

theorem IndexedFrame.symm {F : X → E ≃L[ℝ] E} (h : IndexedFrame F) :
    IndexedFrame (fun x => (F x).symm) := by
  obtain ⟨L, i, hi, hL⟩ := h
  exact ⟨fun n => (L n).symm, i, hi, fun x => congrArg ContinuousLinearEquiv.symm (hL x)⟩

theorem IndexedFrame.apply [MeasurableSpace E] [BorelSpace E]
    {F : X → E ≃L[ℝ] E} (h : IndexedFrame F) :
    Measurable fun p : X × E => F p.1 p.2 := by
  obtain ⟨L, i, hi, hL⟩ := h
  simp_rw [hL]
  have hm : Measurable (Function.uncurry fun n => ⇑(L n)) :=
    measurable_from_prod_countable_right fun n => (L n).continuous.measurable
  exact hm.comp ((hi.comp measurable_fst).prodMk measurable_snd)

variable [FiniteDimensional ℝ E]

private theorem frame_sequence (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ L : ℕ → E ≃L[ℝ] E, ∀ F : E ≃L[ℝ] E, ∀ ε > (0:ℝ),
      ∃ n, ‖F.toContinuousLinearMap - (L n).toContinuousLinearMap‖ < ε := by
  let R := Set.range (fun e : E ≃L[ℝ] E => e.toContinuousLinearMap)
  let : Nonempty R := ⟨⟨_, ContinuousLinearEquiv.refl ℝ E, rfl⟩⟩
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq R
  choose L hL using fun n => (d n).property
  refine ⟨L, fun F ε hε => ?_⟩
  obtain ⟨n, hn⟩ := hd.exists_dist_lt ⟨_, F, rfl⟩ hε
  refine ⟨n, ?_⟩
  change dist F.toContinuousLinearMap (d n).val < ε at hn
  rw [dist_eq_norm, ← hL n] at hn
  exact hn

private theorem approximate_frame {b : ℝ} (hb : 1 < b) (F : E ≃L[ℝ] E)
    (hF : ∀ v, ‖v‖ ≤ ‖F v‖) {L : ℕ → E ≃L[ℝ] E}
    (hL : ∀ H : E ≃L[ℝ] E, ∀ ε > (0:ℝ),
      ∃ n, ‖H.toContinuousLinearMap - (L n).toContinuousLinearMap‖ < ε) :
    ∃ n, ∀ v, ‖F v‖ ≤ ‖L n v‖ ∧ ‖L n v‖ ≤ b * ‖F v‖ := by
  let a := (1+b)/2
  have ha : 0 < a := by dsimp [a]; linarith
  let H := F.trans (LinearEquiv.smulOfNeZero ℝ E a ha.ne').toContinuousLinearEquiv
  obtain ⟨n, hn⟩ := hL H ((b-1)/2) (by linarith)
  refine ⟨n, fun v => ?_⟩
  have h := (abs_norm_sub_norm_le (H v) (L n v)).trans
    (((H.toContinuousLinearMap - (L n).toContinuousLinearMap).le_opNorm v).trans
      (mul_le_mul hn.le (hF v) (norm_nonneg _) (by linarith)))
  have he : H v = a • F v := rfl
  rw [he, norm_smul, Real.norm_of_nonneg ha.le, abs_le] at h
  dsimp [a] at h
  constructor <;> linarith only [h]

/-- Only the norm values at fixed vectors have to be measurable. -/
theorem select_frames {A : Set X} (hA : MeasurableSet A) {b : ℝ} (hb : 1 < b)
    (N : X → E → ℝ) (hm : ∀ v, Measurable fun x => N x v)
    (hl : ∀ x ∈ A, ∀ v, ‖v‖ ≤ N x v)
    (hex : ∀ x ∈ A, ∃ F : E ≃L[ℝ] E, ∀ v, N x v = ‖F v‖) :
    ∃ F : X → E ≃L[ℝ] E, IndexedFrame F ∧
      ∀ x ∈ A, ∀ v, N x v ≤ ‖F x v‖ ∧ ‖F x v‖ ≤ b * N x v := by
  classical
  obtain ⟨L, hL⟩ := frame_sequence E
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq E
  let p (x : X) (n : ℕ) := x ∈ A → ∀ j, N x (d j) ≤ ‖L n (d j)‖ ∧
      ‖L n (d j)‖ ≤ b * N x (d j)
  have hp (x) : ∃ n, p x n := by
    by_cases hx : x ∈ A
    · obtain ⟨H, hH⟩ := hex x hx
      obtain ⟨n, hn⟩ := approximate_frame hb H
        (fun v => (hl x hx v).trans_eq (hH v)) hL
      refine ⟨n, fun _ j => ?_⟩
      rw [hH]
      exact hn _
    exact ⟨0, fun h => (hx h).elim⟩
  have hi : Measurable (fun x => Nat.find (hp x)) := by
    refine measurable_find hp fun n => hA.imp ?_
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun j => (measurableSet_le (hm _) measurable_const).inter
      (measurableSet_le measurable_const (measurable_const.mul (hm _)))
  refine ⟨fun x => L (Nat.find (hp x)), ⟨L, _, hi, fun _ => rfl⟩, fun x hx v => ?_⟩
  have hN : Continuous (N x) := by
    obtain ⟨H, hH⟩ := hex x hx
    rw [funext hH]
    exact H.continuous.norm
  refine hd.induction_on v ?_ (Nat.find_spec (hp x) hx)
  exact (isClosed_le hN (L _).continuous.norm).inter
    (isClosed_le (L _).continuous.norm (continuous_const.mul hN))

end LedrappierYoung
