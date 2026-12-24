import LedrappierYoung.Forecast
import LedrappierYoung.Adapted

/-!
# A pointwise estimate for transverse cell masses

A finite test approximates the fine conditional entropy. On the compact
separation set the test is recovered using the observed prefix and the
transverse cell. Off that set one records the true test value. The
probability bound is valid almost surely for all sufficiently long words.
-/

open MeasureTheory Filter InvariantGraphs ErgodicTheory.Entropy
open SmoothDynamics.GrowthTransport SmoothDynamicsErgodic

namespace LedrappierYoung

variable {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ X}
    {L F : Label X} {m : ℕ}

theorem TransverseChart.cell_cost (G : TransverseChart μ T L F m) (ht : Ergodic T μ)
    (P : Block X) (hstep : ∀ x y, L.l (T x) = L.l (T y) ↔ P.read x = P.read y ∧ L.l x = L.l y)
    (hf : ∀ᵐ x ∂μ, HasRate (fun n => (names ht.measurable P n).mass F.l μ x)
      (-condEntropy μ F.alg (symbolPartition μ P.meas).cells))
    {r : ℝ} (hr : 0 < r) (hmean : (∫ x, G.φ x ∂μ) < r)
    (S : ℕ → Block X) (hS : ∀ n x y, (S n).read x = (S n).read y →
      dist (G.π x) (G.π y) ≤ scale (-r) n) {ε : ℝ} (hε : 0 < ε) :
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
    (fun x hx y hy he hp => hfR x y (G.separates x hx y hy he hp)) hb
  obtain ⟨e, he, hec, heq⟩ := herr K hK hk
  let E : Block X := ⟨Option R.I, inferInstance, inferInstance, inferInstance, e, he⟩
  apply ae_of_large_sets
  intro t ht'
  obtain ⟨V, hV, hv, htrack⟩ := G.tracking ht (fun x y h => ((hstep x y).mp h).2)
    hr hmean hd ht'
  have hdec : Decodes T L P R E S V := by
    filter_upwards [htrack] with n hn
    intro j hj x hx y hy hl hs hp he'
    rcases heq _ _ he' with h | h
    · have hL := hpre x y hl j hp
      exact hsep _ h.1 _ h.2 hL (hn x hx y hy (hS n x y hs) j hj hL)
    · exact h
  refine ⟨V, hv, hdec.transverse_cost ht hV ?_ hf⟩
  change _ + entropy μ (symbolPartition μ he).cells < _
  linarith only [hcost, hec, hε]

end LedrappierYoung
