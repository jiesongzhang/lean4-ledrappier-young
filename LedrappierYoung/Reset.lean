import LedrappierYoung.Branching
import SmoothDynamics.PesinBlocks

/-!
# A finite observation recovering a countable past

Mark visits to one recurrent symbol and record the local index of each transition.
Each mark supplies a starting symbol for decoding the subsequent transitions.
-/

open MeasureTheory Filter Set SmoothDynamics.Subordinate SmoothDynamics.PesinBlocks

namespace LedrappierYoung

/-- A finite observation preserves the transition rule and recovers the entire
countable past at almost every point. Only the first history needs to be typical. -/
theorem BoundedBranches.finite_past {X I : Type} [MeasurableSpace X] [MeasurableSpace I]
    [StandardBorelSpace I] [Countable I] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X ≃ X} {a : X → I} (h : BoundedBranches T a) (ht : Measurable T)
    (hi : Ergodic T.symm μ) (ha : Measurable a) :
    ∃ B : Block X,
      (∀ x y, a x = a y → (B.read (T x) = B.read (T y) ↔ a (T x) = a (T y))) ∧
      (∀ x y, past T a x = past T a y → past T B.read x = past T B.read y) ∧
      ∃ V : Set X, MeasurableSet V ∧ (∀ᵐ x ∂μ, x ∈ V) ∧
        ∀ x ∈ V, ∀ y, past T B.read x = past T B.read y → past T a x = past T a y := by
  classical
  have hpos : ∃ j : I, 0 < μ (a ⁻¹' {j}) := by
    by_contra hnone
    have hnull : μ (⋃ j : I, a ⁻¹' {j}) = 0 :=
      measure_iUnion_null fun i => le_antisymm (le_of_not_gt fun hc => hnone ⟨i, hc⟩) bot_le
    have he : (⋃ j : I, a ⁻¹' {j}) = (univ : Set X) :=
      eq_univ_iff_forall.mpr fun x => mem_iUnion.mpr ⟨a x, rfl⟩
    rw [he, measure_univ] at hnull
    exact one_ne_zero hnull
  obtain ⟨j, hj⟩ := hpos
  obtain ⟨P, hp⟩ := h.code ht ha
  let flag (i : I) := if i = j then true else false
  let B : Block X := ⟨Bool × P.I, inferInstance, inferInstance, inferInstance,
    fun x => (flag (a x), P.read (T.symm x)),
    ((measurable_of_countable flag).comp ha).prodMk (P.meas.comp hi.measurable)⟩
  have hstep (x y : X) (he : a x = a y) :
      B.read (T x) = B.read (T y) ↔ a (T x) = a (T y) := by
    change (flag (a (T x)), P.read (T.symm (T x))) =
      (flag (a (T y)), P.read (T.symm (T y))) ↔ _
    rw [T.symm_apply_apply, T.symm_apply_apply, Prod.mk.injEq, hp x y he]
    exact ⟨And.right, fun e => ⟨congrArg flag e, e⟩⟩
  have hlocal (x y : X) (n : ℕ) (he : past T a x (n+1) = past T a y (n+1)) :
      past T B.read x n = past T B.read y n ↔ past T a x n = past T a y n := by
    have hh := hstep (T.symm^[n+1] x) (T.symm^[n+1] y) he
    simp only [Function.iterate_succ_apply', Equiv.apply_symm_apply] at hh
    exact hh
  refine ⟨B, hstep, fun x y hxy => funext fun n =>
    (hlocal x y n (congrFun hxy (n+1))).mpr (congrFun hxy n), ?_⟩
  let V := ⋂ n : ℕ, ⋃ m ≥ n, (T.symm^[m]) ⁻¹' (a ⁻¹' {j})
  have hVm : MeasurableSet V := .iInter fun n => .iUnion fun m => .iUnion fun _ =>
    hi.measurable.iterate m (ha (measurableSet_singleton j))
  have hV : ∀ᵐ x ∂μ, x ∈ V := by
    filter_upwards [ae_frequent_visits hi (ha (measurableSet_singleton j)) hj] with x hx
    refine mem_iInter.mpr fun n => mem_iUnion₂.mpr ?_
    obtain ⟨m, hm, hjm⟩ := frequently_atTop.mp hx n
    exact ⟨m, hm, hjm⟩
  refine ⟨V, hVm, hV, ?_⟩
  intro x hx y he
  funext n
  obtain ⟨m, hnm, hxj⟩ := mem_iUnion₂.mp (mem_iInter.mp hx n)
  change past T a x m = j at hxj
  have hf : flag (past T a x m) = flag (past T a y m) :=
    congrArg (fun z : Bool × P.I => z.1) (congrFun he m)
  have hm : past T a x m = past T a y m := by
    rw [hxj] at hf ⊢
    by_contra hne
    simp [flag, Ne.symm hne] at hf
  exact Nat.decreasingInduction' (motive := fun i => past T a x i = past T a y i)
    (fun i _ _ hi => (hlocal x y i hi).mp (congrFun he i)) hnm hm

end LedrappierYoung
