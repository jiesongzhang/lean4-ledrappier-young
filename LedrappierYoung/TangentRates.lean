import LedrappierYoung.RegularSplitting
import SmoothDynamicsErgodic.Orbit

/-!
# Identifying the spectrum in the Riemannian tangent spaces

At every regular point the growth rates of the iterated manifold derivative
determine the splitting. The coordinate change at each endpoint has both
norms uniformly bounded. The proof of the converse splits a vector across
a spectral threshold and excludes cancellation by comparing the two rates.
-/

open MeasureTheory ErgodicTheory Manifold Bundle Filter
open SmoothDynamics.Frame SmoothDynamics.GrowthTransport SmoothDynamics.MatrixFlags
open SmoothDynamics.QuotientFlags
open scoped Topology

namespace LedrappierYoung

variable {d k : ℕ}

private theorem sublevel_mem {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {V : Fin k → Submodule ℝ W} {r : Fin k → ℝ} {P : ℕ → W →L[ℝ] W}
    (ht : iSup V = ⊤) (hinj : ∀ n, Function.Injective (P n))
    (hr : ∀ S : Finset (Fin k), ∀ w ∈ (⨆ i ∈ S, V i), w ≠ 0 →
      ∃ i ∈ S, HasRate (fun n => ‖P n w‖) (r i))
    {t : ℝ} {v : W} (hv : HasRate (fun n => ‖P n v‖) t) :
    v ∈ band V {i | r i ≤ t} := by
  classical
  let S := Finset.univ.filter (fun i => r i ≤ t)
  let A : Finset (Fin k) → Submodule ℝ W := fun I => ⨆ i ∈ I, V i
  have htop : A S ⊔ A Sᶜ = ⊤ := by
    refine top_unique (ht ▸ ?_ : ⊤ ≤ _)
    refine iSup_le fun i => ?_
    by_cases h : i ∈ S
    · exact le_sup_of_le_left (le_iSup₂_of_le i h le_rfl)
    · exact le_sup_of_le_right (le_iSup₂_of_le i (Finset.mem_compl.mpr h) le_rfl)
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp
    (show v ∈ A S ⊔ A Sᶜ by rw [htop]; exact Submodule.mem_top)
  by_cases hw₀ : w = 0
  · rw [hw₀, add_zero]
    simpa [A, S, band] using hu
  obtain ⟨j, hj, hjr⟩ := hr _ _ hw hw₀
  have htj : t < r j := by simpa [S] using hj
  apply (htj.ne _).elim
  refine tendsto_nhds_unique hv.2 ?_
  by_cases hu₀ : u = 0
  · rw [hu₀, zero_add]
    exact hjr.2
  obtain ⟨i, hi, hir⟩ := hr _ _ hu hu₀
  have hit : r i ≤ t := (Finset.mem_filter.mp hi).2
  have hn {z : W} (hz : z ≠ 0) (n : ℕ) : P n z ≠ 0 :=
    fun h => hz (hinj n (h.trans (map_zero _).symm))
  simp only [map_add]
  exact tendsto_log_norm_add_of_lt (hn hu₀) (hn hw₀) (hit.trans_lt htj) hir.2 hjr.2

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "F(" d "," x ")" => TangentSpace I(d) x

/-- A spectral splitting stated in the Riemannian tangent fibers. -/
structure TangentRates (d : ℕ) {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [ChartedSpace V(d) X] [RiemannianBundle (fun x : X => F(d,x))]
    (T : X ≃ᵐ X) (x : X) {k : ℕ} (lam : Fin k → ℝ)
    (W : Fin k → Submodule ℝ (F(d,x))) : Prop where
  total : iSup W = ⊤
  indep : iSupIndep W
  forward : ∀ v, v ≠ 0 → ∃ i, HasRate (tangentNorm d T x v) (lam i)
  realized : ∀ i, ∃ v : F(d,x), v ≠ 0 ∧ HasRate (tangentNorm d T x v) (lam i) ∧
    HasRate (tangentNorm d T.symm x v) (-lam i)
  test : ∀ i v, v ∈ W i ↔ v = 0 ∨ HasRate (tangentNorm d T x v) (lam i) ∧
    HasRate (tangentNorm d T.symm x v) (-lam i)

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [ChartedSpace V(d) X]
    [IsManifold I(d) 1 X] [RiemannianBundle (fun x : X => F(d,x))]
    {μ : Measure X} {T : X ≃ᵐ X} {U : Set X} {a : Choice d X}
    {lam : Fin k → ℝ} {E : Fin k → X → Submodule ℝ V(d)} {rank : Finset (Fin k) → ℕ}

/-- Pull a subspace in the measured frame back to the tangent fiber. -/
noncomputable def tangentBand (a : Choice d X) (x : X) (S : Submodule ℝ V(d)) :
    Submodule ℝ (F(d,x)) :=
  Submodule.orderIsoMapComap (a.e x).symm.toLinearEquiv S

theorem mem_tangentBand (a : Choice d X) (x : X) (S : Submodule ℝ V(d)) (v : F(d,x)) :
    v ∈ tangentBand a x S ↔ a.e x v ∈ S :=
  Submodule.mem_map_equiv (e := (a.e x).symm.toLinearEquiv) _

theorem rank_tangentBand (a : Choice d X) (x : X) (S : Submodule ℝ V(d)) :
    Module.finrank ℝ (tangentBand a x S) = Module.finrank ℝ S :=
  ((a.e x).symm.toLinearEquiv.submoduleMap S).finrank_eq.symm

theorem tangentBand_iSup (a : Choice d X) (x : X) {ι : Sort*} (S : ι → Submodule ℝ V(d)) :
    tangentBand a x (⨆ i, S i) = ⨆ i, tangentBand a x (S i) :=
  (Submodule.orderIsoMapComap (a.e x).symm.toLinearEquiv).map_iSup S

section

variable (R : RegularSplitting μ T (gen a T) U k lam E rank)
include R

/-- Equivariance for the manifold derivative in the original tangent spaces. -/
theorem RegularSplitting.tangent_equiv (x : X) (hx : x ∈ U) (i : Fin k) :
    (tangentBand a x (E i x)).map (mfderiv I(d) I(d) T x).toLinearMap =
      tangentBand a (T x) (E i (T x)) := by
  have hm : (E i x).map (mat a a T x).toLinearMap = E i (T x) := by
    simpa [to_gen] using (R.band {i}).equiv x hx
  have he (v : F(d,x)) : mat a a T x (a.e x v) = a.e (T x) (mfderiv I(d) I(d) T x v) := by
    simp [mat]
  ext w
  rw [mem_tangentBand, ← hm]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨_, (mem_tangentBand a x _ v).mp hv, he v⟩
  · rintro ⟨t, ht, h⟩
    obtain ⟨v, rfl⟩ := (a.e x).surjective t
    exact ⟨v, (mem_tangentBand a x _ v).mpr ht, (a.e _).injective ((he v).symm.trans h)⟩

/-- The ranks of all bands agree with their tangent multiplicities. -/
theorem RegularSplitting.tangent_rank (x : X) (hx : x ∈ U) (S : Finset (Fin k)) :
    Module.finrank ℝ (⨆ i ∈ S, tangentBand a x (E i x) : Submodule ℝ (F(d,x))) = rank S := by
  have hr := rank_tangentBand a x (⨆ i ∈ S, E i x)
  rw [tangentBand_iSup] at hr
  have he : (fun i => tangentBand a x (⨆ _ : i ∈ S, E i x)) =
      fun i => ⨆ _ : i ∈ S, tangentBand a x (E i x) := by
    funext i
    exact tangentBand_iSup a x (fun _ : i ∈ S => E i x)
  rw [he] at hr
  exact hr.trans ((R.band S).rank x hx)

/-- The spectrum and pure exponent spaces are determined by the forward
and backward Riemannian derivatives of the iterates. -/
theorem RegularSplitting.tangent_rates (hT : ContMDiff I(d) I(d) 1 T)
    (hi : ContMDiff I(d) I(d) 1 T.symm)
    (x : X) (hx : x ∈ U) : TangentRates d T x lam (fun i => tangentBand a x (E i x)) := by
  let A := gen a T
  let W := fun i => E i x
  let B := fun n : ℕ => backwardOrbitCLM A T x n
  let C := fun n : ℕ => backwardOrbitCLM A T x (-(n : ℤ))
  have hB (n) : Function.Injective (B n) := cocycleZ_injective (R.band ∅).det T x _
  have hC (n) : Function.Injective (C n) := cocycleZ_injective (R.band ∅).det T x _
  have rates (S : Finset (Fin k)) (w : V(d)) (hw : w ∈ ⨆ i ∈ S, W i) (hn : w ≠ 0) :
      (∃ j ∈ S, HasRate (fun n => ‖C n w‖) (lam j)) ∧
      (∃ i ∈ S, HasRate (fun n => ‖B n w‖) (-lam i)) := by
    obtain ⟨i, hi', j, hj, hb, hc⟩ := R.rates x hx S w hw hn
    refine ⟨⟨j, hj, Eventually.of_forall fun n => norm_pos_iff.mpr
      (fun h => hn (hC n (h.trans (map_zero _).symm))), ?_⟩,
      i, hi', Eventually.of_forall fun n => norm_pos_iff.mpr
      (fun h => hn (hB n (h.trans (map_zero _).symm))), ?_⟩
    · simpa only [div_eq_inv_mul] using hc
    · simpa only [div_eq_inv_mul] using hb
  have semi : Function.Semiconj id T T.toEquiv := fun _ => rfl
  have hf (v : F(d,x)) (r : ℝ) : HasRate (fun n => ‖C n (a.e x v)‖) r ↔
      HasRate (tangentNorm d T x v) r := by
    simp only [C, backwardOrbitCLM, neg_neg, cocycleZ_natCast]
    exact forward_rate_iff a hT semi x v r
  have hb (v : F(d,x)) (r : ℝ) : HasRate (fun n => ‖B n (a.e x v)‖) r ↔
      HasRate (tangentNorm d T.symm x v) r := by
    simp only [B, backwardOrbitCLM, cocycleZ_neg, cocycle_backwardGen]
    exact backward_rate_iff a (F := T.toEquiv) hT hi semi x v r
  have total : iSup W = ⊤ := (R.internal x hx).submodule_iSup_eq_top
  have ind : iSupIndep W := (R.internal x hx).submodule_iSupIndep
  have pure (i) (v : F(d,x)) (hv : a.e x v ∈ W i) (hn : a.e x v ≠ 0) :
      HasRate (tangentNorm d T x v) (lam i) ∧ HasRate (tangentNorm d T.symm x v) (-lam i) := by
    rw [← hf, ← hb]
    simpa using rates {i} _ (by simpa using hv) hn
  let e := Submodule.orderIsoMapComap (a.e x).symm.toLinearEquiv
  refine ⟨?_, ind.map_orderIso e, ?_, ?_, ?_⟩
  · change (⨆ i, e (W i)) = ⊤
    rw [← e.map_iSup, total, e.map_top]
  · intro v hn
    have hv : a.e x v ∈ ⨆ i ∈ (Finset.univ : Finset (Fin k)), W i := by
      simp [total]
    obtain ⟨i, _, hr⟩ := (rates _ _ hv (mt (a.e _).map_eq_zero_iff.mp hn)).1
    exact ⟨i, (hf v _).mp hr⟩
  · intro i
    obtain ⟨w, hw, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (R.nonzero x hx i)
    obtain ⟨v, rfl⟩ := (a.e x).surjective w
    exact ⟨v, mt (a.e _).map_eq_zero_iff.mpr hn, pure i v hw hn⟩
  · intro i v
    rw [mem_tangentBand]
    by_cases hn : v = 0
    · simp [hn]
    rw [or_iff_right hn]
    refine ⟨fun h => pure i v h (mt (a.e _).map_eq_zero_iff.mp hn), ?_⟩
    rw [← hf, ← hb]
    rintro ⟨h₁, h₂⟩
    have h : a.e x v ∈ SmoothDynamics.QuotientFlags.band W {j | lam j ≤ lam i} ⊓
        SmoothDynamics.QuotientFlags.band W {j | -lam j ≤ -lam i} :=
      ⟨sublevel_mem total hC (fun S w hw hw' => (rates S w hw hw').1) h₁,
       sublevel_mem total hB (r := fun j => -lam j) (fun S w hw hw' => (rates S w hw hw').2) h₂⟩
    have he : {j | lam j ≤ lam i} ∩ {j | -lam j ≤ -lam i} = ({i} : Set (Fin k)) := by
      ext j
      simp [le_antisymm_iff.symm, R.strict.injective.eq_iff]
    rw [band_inf_band ind, he] at h
    simpa [SmoothDynamics.QuotientFlags.band, W] using h

end
end LedrappierYoung
