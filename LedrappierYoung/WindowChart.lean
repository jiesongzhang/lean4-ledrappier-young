import LedrappierYoung.Forecast
import LedrappierYoung.Adapted

/-!
# Transverse tracking on large sets at both endpoints

To recover a test at time `j`, tracking is only needed if the initial and
time-`j` points are in a fixed large set. Intermediate iterates may leave it.
The pointwise cost charges a correction each time the endpoint is exceptional.
-/

open MeasureTheory Filter Set InvariantGraphs ErgodicTheory.Entropy
open SmoothDynamics.GrowthTransport SmoothDynamicsErgodic

namespace LedrappierYoung

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {T : X ≃ X}
    {L F : Label X} {m : ℕ} {p : ℝ}

/-- A bounded coordinate separating fine labels inside each coarse fibre.
The precision at the start is fixed by the horizon. Only the two endpoints
of the tracked segment must belong to the large set. -/
structure WindowChart (μ : Measure X) (T : X ≃ X) (L F : Label X) (m : ℕ) (p : ℝ) where
  π : X → Fin m → ℝ
  measurable : Measurable π
  bounded : ∀ x, ‖π x‖ ≤ 1
  domain : Set X
  full : ∀ᵐ x ∂μ, x ∈ domain
  separates : ∀ x ∈ domain, ∀ y ∈ domain, L.l x = L.l y → π x = π y → F.l x = F.l y
  tracking : ∀ d > (0 : ℝ), ∀ β > (0 : ℝ), ∃ V : Set X, MeasurableSet V ∧ μ.real Vᶜ < β ∧
    ∀ᶠ n in atTop, ∀ x ∈ V, ∀ y ∈ V, dist (π x) (π y) ≤ scale (-p) n →
      ∀ j < n, T^[j] x ∈ V → T^[j] y ∈ V → L.l (T^[j] x) = L.l (T^[j] y) →
        dist (π (T^[j] x)) (π (T^[j] y)) < d

variable [IsProbabilityMeasure μ]

/-- An integrable one-step expansion bound gives endpoint tracking at
every positive slope above the mean log expansion. -/
def TransverseChart.window (G : TransverseChart μ T L F m)
    (back : ∀ x y, L.l (T x) = L.l (T y) → L.l x = L.l y) (ht : Ergodic T μ)
    {r : ℝ} (hr : 0 < r) (hmean : (∫ x, G.φ x ∂μ) < r) : WindowChart μ T L F m r where
  π := G.π
  measurable := G.measurable
  bounded := G.bounded
  domain := G.domain
  full := G.full
  separates := G.separates
  tracking := by
    intro d hd β hβ
    obtain ⟨V, hV, hv, htrack⟩ := G.tracking ht back hr hmean hd hβ
    refine ⟨V, hV, hv, ?_⟩
    filter_upwards [htrack] with n hn
    exact fun x hx y hy h j hj _ _ => hn x hx y hy h j hj

variable [StandardBorelSpace X]

omit [IsProbabilityMeasure μ] in
/-- At time `j`, intersect the large set with the points whose time-`0`
predecessor also belongs to it. Invariance controls both losses uniformly. -/
theorem WindowChart.resolves (G : WindowChart μ T L F m p)
    (ht : Ergodic T μ) (hp : 0 < p) : Resolves μ T L G.π (p * m) := by
  intro d hd b hb
  obtain ⟨V, hV, hv, htrack⟩ := G.tracking d hd _ (half_pos hb)
  let e : X ≃ᵐ X := ⟨T, ht.toMeasurePreserving.measurable,
    GeometricBound.inverse_measurable ht.toMeasurePreserving.measurable⟩
  have hi : MeasurePreserving T.symm μ μ := MeasurePreserving.symm e ht.toMeasurePreserving
  have hleft : Function.LeftInverse T.symm T := T.symm_apply_apply
  obtain ⟨Q, hQ, hgrid⟩ := exists_transverse_grid G.measurable G.bounded hp
  refine ⟨Q, hQ, ?_⟩
  filter_upwards [htrack] with n hn
  intro j hj
  refine ⟨V ∩ T.symm^[j] ⁻¹' V, hV.inter ((hi.iterate j).measurable hV), ?_, ?_⟩
  · rw [compl_inter, ← preimage_compl]
    apply (measureReal_union_le _ _).trans_lt
    rw [(hi.iterate j).measureReal_preimage hV.compl.nullMeasurableSet]
    linarith only [hv]
  · intro x y hx hy he hq
    obtain ⟨hxj, hx₀⟩ := hx
    obtain ⟨hyj, hy₀⟩ := hy
    rw [mem_preimage, hleft.iterate j x] at hx₀
    rw [mem_preimage, hleft.iterate j y] at hy₀
    exact hn x hx₀ y hy₀ (by simpa only [scale, mul_neg, neg_mul] using hgrid n x y hq)
      j hj hxj hyj he

/-- A finite test is recovered from the observed prefix and the transverse
cell when the endpoint lies in both the separation and tracking sets.
Elsewhere the correction records the test itself. -/
theorem WindowChart.cell_cost (G : WindowChart μ T L F m p) (ht : Ergodic T μ)
    (P : Block X) (hstep : ∀ x y, L.l (T x) = L.l (T y) ↔ P.read x = P.read y ∧ L.l x = L.l y)
    (hf : ∀ᵐ x ∂μ, HasRate (fun n => (names ht.measurable P n).mass F.l μ x)
      (-condEntropy μ F.alg (symbolPartition μ P.meas).cells))
    (S : ℕ → Block X) (hS : ∀ n x y, (S n).read x = (S n).read y →
      dist (G.π x) (G.π y) ≤ scale (-p) n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop,
      (S n).mass L.l μ x * (names ht.measurable P n).mass F.l μ x ≤
        scale ε n * (names ht.measurable P n).mass L.l μ x := by
  have hpre (x y : X) (he : L.l x = L.l y) (j : ℕ)
      (h : ∀ k < j, P.read (T^[k] x) = P.read (T^[k] y)) :
      L.l (T^[j] x) = L.l (T^[j] y) := by
    induction j with
    | zero => exact he
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hstep]
      exact ⟨h j (Nat.lt_succ_self _), ih fun k hk => h k (Nat.lt_succ_of_lt hk)⟩
  have hδ : 0 < ε / 3 := by positivity
  obtain ⟨R, hfR, hcost⟩ := finite_test F (symbolPartition μ P.meas) hδ
  let _ : MeasurableSpace (Option R.I) := ⊤
  let _ : MeasurableSingletonClass (Option R.I) := ⟨fun _ => trivial⟩
  obtain ⟨b, hb, herr⟩ := exceptional_entropy (μ := μ) R.meas hδ
  obtain ⟨K, hK, hk, d, hd, hsep⟩ := separate_test (μ := μ) L R G.measurable G.full
    (fun x hx y hy he hp => hfR x y (G.separates x hx y hy he hp)) (half_pos hb)
  apply ae_of_large_sets
  intro t ht'
  obtain ⟨V, hV, hv, htrack⟩ := G.tracking d hd _ (lt_min (half_pos hb) ht')
  obtain ⟨hvb, hvt⟩ := lt_min_iff.mp hv
  have hsmall : μ.real (K ∩ V)ᶜ < b := by
    rw [compl_inter]
    exact (measureReal_union_le _ _).trans_lt (by linarith only [hk, hvb])
  obtain ⟨e, he, hec, heq⟩ := herr _ (hK.inter hV) hsmall
  let E : Block X := ⟨Option R.I, inferInstance, inferInstance, inferInstance, e, he⟩
  have hdec : Decodes T L P R E S V := by
    filter_upwards [htrack] with n hn
    intro j hj x hx y hy hl hs hp he'
    rcases heq _ _ he' with h | h
    · have hL := hpre x y hl j hp
      exact hsep _ h.1.1 _ h.2.1 hL
        (hn x hx y hy (hS n x y hs) j hj h.1.2 h.2.2 hL)
    · exact h
  refine ⟨V, hvt, hdec.transverse_cost ht hV ?_ hf⟩
  change _ + entropy μ (symbolPartition μ he).cells < _
  linarith only [hcost, hec, hε]

end LedrappierYoung
