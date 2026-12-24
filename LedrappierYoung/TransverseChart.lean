import LedrappierYoung.TransverseRecovery
import LedrappierYoung.TransverseGrid
import LedrappierYoung.TransverseEnvelope
import LedrappierYoung.Slack

/-!
# An entropy bound from a local transverse Lipschitz estimate

A transverse coordinate distinguishes fine atoms within each coarse atom.
Its expansion bound and the radius on which that bound holds may both vary
along the orbit. Only their logarithms must be integrable.
-/

open Filter MeasureTheory MeasurableSpace Set InvariantGraphs ErgodicTheory.Entropy
open scoped Topology

namespace LedrappierYoung

variable {X : Type} [mX : MeasurableSpace X] {μ : Measure X} {T : X ≃ X}
    {L F : Label X} {m : ℕ}

/-- The coordinate may be Borel and the estimate need only hold on a conull set.
The pair must belong to one coarse atom at the next time. The coordinate
need not take a single value on each fine atom. -/
structure TransverseChart (μ : Measure X) (T : X ≃ X) (L F : Label X) (m : ℕ) where
  π : X → Fin m → ℝ
  measurable : Measurable π
  bounded : ∀ x, ‖π x‖ ≤ 1
  domain : Set X
  full : ∀ᵐ x ∂μ, x ∈ domain
  separates : ∀ x ∈ domain, ∀ y ∈ domain, L.l x = L.l y → π x = π y → F.l x = F.l y
  φ : X → ℝ
  ψ : X → ℝ
  expansion : Integrable φ μ
  radius : Integrable ψ μ
  estimate : ∀ x ∈ domain, ∀ y ∈ domain, L.l (T x) = L.l (T y) →
    dist (π x) (π y) < Real.exp (-|ψ x|) →
    dist (π (T x)) (π (T y)) ≤ Real.exp (φ x) * dist (π x) (π y)

namespace TransverseChart

variable (G : TransverseChart μ T L F m)

/-- A bound at the final time is obtained by induction. Before each step
the initial precision compensates for the current inverse radius as well. -/
private theorem follow (back : ∀ x y, L.l (T x) = L.l (T y) → L.l x = L.l y)
    {x y : X} (hx : ∀ k : ℕ, T^[k] x ∈ G.domain) (hy : ∀ k : ℕ, T^[k] y ∈ G.domain)
    {n : ℕ} {r : ℝ} (hd : dist (G.π x) (G.π y) ≤ Real.exp (-(n : ℝ) * r))
    (hsmall : ∀ k ≤ n, birkhoffSum T G.φ k x + |G.ψ (T^[k] x)| - n * r < 0)
    (j : ℕ) (hj : j ≤ n) (he : L.l (T^[j] x) = L.l (T^[j] y)) :
    dist (G.π (T^[j] x)) (G.π (T^[j] y)) ≤ Real.exp (birkhoffSum T G.φ j x - n * r) := by
  induction j with
  | zero => simpa [neg_mul] using hd
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at he ⊢
    have hj' := Nat.le_of_succ_le hj
    have h := ih hj' (back _ _ he)
    have hrad := h.trans_lt (Real.exp_lt_exp.mpr
      (show birkhoffSum T G.φ j x - n * r < -|G.ψ (T^[j] x)| by linarith [hsmall j hj']))
    refine (G.estimate _ (hx j) _ (hy j) he hrad).trans ?_
    rw [birkhoffSum_succ_apply, add_comm, add_sub_assoc, Real.exp_add]
    exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le

variable [StandardBorelSpace X] [IsProbabilityMeasure μ]

omit [StandardBorelSpace X] in
/-- On a single large set, exponentially close initial coordinates stay
within a prescribed tolerance at every time with matching coarse labels.
The set is independent of both the horizon and the observation time. -/
theorem tracking (ht : Ergodic T μ)
    (back : ∀ x y, L.l (T x) = L.l (T y) → L.l x = L.l y)
    {r : ℝ} (hr : 0 < r) (hmean : (∫ x, G.φ x ∂μ) < r)
    {d b : ℝ} (hd : 0 < d) (hb : 0 < b) :
    ∃ V : Set X, MeasurableSet V ∧ μ.real Vᶜ < b ∧
      ∀ᶠ n in atTop, ∀ x ∈ V, ∀ y ∈ V, dist (G.π x) (G.π y) ≤ scale (-r) n →
        ∀ j < n, L.l (T^[j] x) = L.l (T^[j] y) →
          dist (G.π (T^[j] x)) (G.π (T^[j] y)) < d := by
  obtain ⟨s, hs, hsr⟩ := exists_between (max_lt hr hmean)
  obtain ⟨hs₀, hsm⟩ := max_lt_iff.mp hs
  obtain ⟨U, hU, hu, C, hC⟩ := transverse_envelope ht G.expansion G.radius hsm hb
  have ha : ∀ᵐ x ∂μ, ∀ j : ℕ, T^[j] x ∈ G.domain := ae_all_iff.mpr fun j =>
    (ht.toMeasurePreserving.iterate j).quasiMeasurePreserving.ae G.full
  obtain ⟨N, hn, hN, hz⟩ := exists_measurable_superset_of_null (ae_iff.mp ha)
  let V := U ∩ Nᶜ
  have hv : μ.real Vᶜ < b := by
    unfold V
    rw [compl_inter, compl_compl]
    apply (measureReal_union_le _ _).trans_lt
    simpa [measureReal_def, hz] using hu
  have hfull (x : X) (hx : x ∈ V) : ∀ j : ℕ, T^[j] x ∈ G.domain :=
    Classical.byContradiction fun h => hx.2 (hn h)
  refine ⟨V, hU.inter hN.compl, hv, ?_⟩
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt ((C - min 0 (Real.log d)) / (r - s))
  filter_upwards [eventually_ge_atTop n₀] with n hn'
  have hn'' := (div_lt_iff₀ (sub_pos.mpr hsr)).mp
    (hn₀.trans_le (Nat.cast_le.mpr hn'))
  intro x hx y hy hdist j hj he
  rw [scale, mul_neg, ← neg_mul] at hdist
  have hbound (k : ℕ) (hk : k ≤ n) :
      birkhoffSum T G.φ k x + |G.ψ (T^[k] x)| - n * r < min 0 (Real.log d) := by
    have hk' := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hs₀.le
    linarith only [hk', hn'', hC x hx.1 k]
  have h := G.follow back (hfull x hx) (hfull y hy) hdist
    (fun k hk => (lt_min_iff.mp (hbound k hk)).1) j hj.le he
  refine h.trans_lt ?_
  rw [← Real.exp_log hd, Real.exp_lt_exp]
  linarith only [(lt_min_iff.mp (hbound j hj.le)).2, abs_nonneg (G.ψ (T^[j] x))]

/-- Every grid with slope above both zero and the mean log expansion
resolves the coordinate in measure over entire finite orbit segments. -/
theorem resolves (ht : Ergodic T μ)
    (back : ∀ x y, L.l (T x) = L.l (T y) → L.l x = L.l y)
    {r : ℝ} (hr : 0 < r) (hmean : (∫ x, G.φ x ∂μ) < r) :
    Resolves μ T L G.π (r * m) := by
  intro d hd b hb
  obtain ⟨V, hV, hv, htrack⟩ := G.tracking ht back hr hmean hd hb
  let e : X ≃ᵐ X := ⟨T, ht.toMeasurePreserving.measurable,
    GeometricBound.inverse_measurable ht.toMeasurePreserving.measurable⟩
  have hi : MeasurePreserving T.symm μ μ := MeasurePreserving.symm e ht.toMeasurePreserving
  have hleft : Function.LeftInverse T.symm T := T.symm_apply_apply
  obtain ⟨Q, hQ, hgrid⟩ := exists_transverse_grid G.measurable G.bounded hr
  refine ⟨Q, hQ, ?_⟩
  filter_upwards [htrack] with n hn
  intro j hj
  refine ⟨T.symm^[j] ⁻¹' V, (hi.iterate j).measurable hV, ?_, ?_⟩
  · rw [← preimage_compl, (hi.iterate j).measureReal_preimage hV.compl.nullMeasurableSet]
    exact hv
  · intro x y hx hy he hq
    rw [mem_preimage, hleft.iterate j x] at hx
    rw [mem_preimage, hleft.iterate j y] at hy
    exact hn x hx y hy (by simpa only [scale, mul_neg, neg_mul] using hgrid n x y hq) j hj he

end TransverseChart

variable [StandardBorelSpace X] [IsProbabilityMeasure μ]

/-- Coordinates may depend on the slack in the exponent. This includes
a fixed chart whose mean log expansion is at most χ. -/
def TransverseBound (μ : Measure X) (T : X ≃ X) (L F : Label X) (m : ℕ) (χ : ℝ) : Prop :=
  ∀ r > χ, ∃ G : TransverseChart μ T L F m, (∫ x, G.φ x ∂μ) < r

omit [StandardBorelSpace X] [IsProbabilityMeasure μ] in
theorem TransverseChart.bound (G : TransverseChart μ T L F m)
    {χ : ℝ} (h : (∫ x, G.φ x ∂μ) ≤ χ) : TransverseBound μ T L F m χ :=
  fun _ hr => ⟨G, h.trans_lt hr⟩

/-- A local geometric estimate suffices to bound the entropy increment
before the existence of either conditional dimension has been established. -/
theorem TransverseBound.entropy_gap {χ : ℝ} {I : Type} [Fintype I]
    (H : TransverseBound μ T L F m χ) (ht : Ergodic T μ) (hχ : 0 ≤ χ)
    (P : MeasurePartition μ I)
    (hstep : L.alg ⊔ generatedSigmaAlgebra μ P ≤ L.alg.comap T) :
    condEntropy μ L.alg P.cells - condEntropy μ F.alg P.cells ≤ χ * m := by
  have hm : Measurable[L.space.comap (L.l ∘ T)] L.l :=
    measurable_iff_comap_le.mpr (by
      rw [← MeasurableSpace.comap_comp]
      exact le_sup_left.trans hstep)
  have back (x y : X) (h : L.l (T x) = L.l (T y)) : L.l x = L.l y := hm.factorsThrough h
  apply ge_of_tendsto (f := fun r : ℝ => r * m)
    (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.mul continuous_const |>.tendsto χ)
      (s := Ioi χ))
  filter_upwards [self_mem_nhdsWithin] with r hr
  obtain ⟨G, hG⟩ := H r hr
  exact (G.resolves ht back (hχ.trans_lt hr) hG).entropy_gap ht.toMeasurePreserving P hstep
    G.measurable G.full G.separates

end LedrappierYoung
