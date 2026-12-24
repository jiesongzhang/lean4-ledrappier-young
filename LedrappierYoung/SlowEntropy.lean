import LedrappierYoung.StableEntropy
import Terminal
import SmoothDynamics.BoundaryClearance

/-!
# Entropy from finite-time tracking

For every prescribed resolution use finite observations whose boundary
clearances decay more slowly than the tracking error. Their finite products
form a generating sequence. Shannon–McMillan–Breiman bounds the entropy of
each product by the exponential cost of a tracking ball. No common radius,
uniform starting time, or contraction at infinite time is needed.
-/

open Filter MeasureTheory MeasurableSpace Metric Set ErgodicTheory.Krieger ErgodicTheory.Entropy
open InvariantGraphs.PartitionBridge SmoothDynamics.BoundaryClearance
open scoped Topology

namespace LedrappierYoung

variable {X : Type} [mX : MeasurableSpace X] [MetricSpace X] [CompactSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X} {ε D : ℝ}

/-- The entropy of any finite observation whose length-`n` atoms contain
the indicated balls is at most their exponential mass cost. -/
private theorem ball_cost {Y : Type} [MeasurableSpace Y] [Fintype Y] [StandardBorelSpace Y]
    {a : X → Y} (ht : Ergodic T μ) (ha : Measurable a)
    (hc : ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, ∀ y ∈ ball x (Real.exp (-(n:ℝ)*ε)),
      ∀ j : ℕ, j < n → a (T^[j] x) = a (T^[j] y))
    (hm : ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (Real.exp (-(n:ℝ)*D)) ≤
      μ (ball x (Real.exp (-(n:ℝ)*ε)))) :
    ksEntropyPartition T (symbol μ ha) ≤ D := by
  let P := symbol μ ha
  obtain ⟨x, hx, hm', hl⟩ := (hc.and (hm.and (ae_tendsto_div_infoFun ht P))).exists
  apply le_of_tendsto hl
  filter_upwards [hx, hm', eventually_gt_atTop 0] with n h hmass hn
  have hs : ball x (Real.exp (-(n:ℝ)*ε)) ⊆ atomOf ht.toMeasurePreserving P n x := by
    intro y hy
    rw [atomOf, ksJoin_cells, ksJoinCells_apply, mem_iInter]
    intro j
    change a (T^[j.val] y) = _
    rw [← h _ hy _ j.isLt]
    exact itinerary_spec ht.toMeasurePreserving P n x j
  have hle := ENNReal.toReal_mono (measure_ne_top μ _) (hmass.trans (measure_mono hs))
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hle
  have hlog := Real.log_le_log (Real.exp_pos _) hle
  rw [Real.log_exp] at hlog
  rw [infoFun, div_le_iff₀ (Nat.cast_pos.mpr hn : 0 < (n : ℝ))]
  linarith only [hlog]

/-- A summable clearance sequence works at any fixed observation resolution.
The exponent is chosen with slack to absorb the centre-dependent constant. -/
private theorem fine_names (ht : MeasurePreserving T μ μ) (hε : 0 < ε)
    (hs : ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, ∀ y ∈ ball x (Real.exp (-(n:ℝ)*ε)),
      ∀ j : ℕ, j ≤ n → dist (T^[j] x) (T^[j] y) ≤ Real.exp (-(n:ℝ)*(ε/2)))
    {r : ℝ} (hr : 0 < r) :
    ∃ k : ℕ, ∃ a : X → Fin k → Bool, Measurable a ∧
      (∀ x y, a x = a y → dist x y < r) ∧
      ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, ∀ y ∈ ball x (Real.exp (-(n:ℝ)*ε)),
        ∀ j : ℕ, j < n → a (T^[j] x) = a (T^[j] y) := by
  let ρ := Real.exp (-ε/4)
  have hρ : 0 < ρ := Real.exp_pos _
  have hlt : ρ < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hε])
  obtain ⟨k, a, ha, hf, hc⟩ := exists_fine_label ht hr
    (r := fun n => ρ ^ n) (pow_pos hρ) (summable_geometric_of_lt_one hρ.le hlt)
  refine ⟨k, a, ha, hf, ?_⟩
  filter_upwards [hs, hc] with x hx h
  obtain ⟨δ, hd, hh⟩ := h
  filter_upwards [hx, (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hlt).eventually
    (gt_mem_nhds hd)] with n hn hδ y hy j hj
  apply hh
  refine (hn y hy j hj.le).trans_lt ?_
  have eq : Real.exp (-(n:ℝ)*(ε/2)) = ρ ^ n * ρ ^ n := by
    unfold ρ
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    ring_nf
  rw [eq]
  exact (mul_lt_mul_of_pos_right hδ (pow_pos hρ _)).trans_le
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ.le hlt.le hj.le) hd.le)

/-- The entropy bound survives passage from the finite products of the
fine observations to every finite measurable partition. -/
theorem ksEntropyPartition_le_of_tracking {ι : Type} [Fintype ι]
    (ht : Ergodic T μ) (hε : 0 < ε)
    (hs : ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, ∀ y ∈ ball x (Real.exp (-(n:ℝ)*ε)),
      ∀ j : ℕ, j ≤ n → dist (T^[j] x) (T^[j] y) ≤ Real.exp (-(n:ℝ)*(ε/2)))
    (hm : ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (Real.exp (-(n:ℝ)*D)) ≤
      μ (ball x (Real.exp (-(n:ℝ)*ε)))) (Q : MeasurePartition μ ι) :
    ksEntropyPartition T Q ≤ D := by
  choose k a ha hf hc using fun j : ℕ =>
    fine_names ht.toMeasurePreserving hε hs (r := 1 / ((j:ℝ)+1)) (by positivity)
  let F (m : ℕ) := (j : Fin m) → Fin (k j) → Bool
  let w (m : ℕ) (x : X) : F m := fun j => a j x
  have hw (m : ℕ) : Measurable (w m) := measurable_pi_iff.mpr fun j => ha j
  let G := fun m => (inferInstance : MeasurableSpace (F m)).comap (w m)
  have hG (m : ℕ) : Measurable[G m] (w m) := Measurable.of_comap_le le_rfl
  have hle (m : ℕ) : G m ≤ mX := (hw m).comap_le
  have hmono : Monotone G := by
    intro m n hmn
    have hp : Measurable (fun z : F n => fun j : Fin m => z (j.castLE hmn)) :=
      measurable_pi_iff.mpr fun j => measurable_pi_apply _
    exact (hp.comp (hG n)).comap_le
  have hsup : (⨆ m, G m) = mX := by
    let φ := fun x (j : ℕ) => a j x
    have hmφ : Measurable φ := measurable_pi_iff.mpr ha
    have hinj : Function.Injective φ := by
      intro x y hxy
      refine dist_eq_zero.mp (le_antisymm ?_ dist_nonneg)
      exact ge_of_tendsto tendsto_one_div_add_atTop_nhds_zero_nat
        (Eventually.of_forall fun j => (hf j x y (congrFun hxy j)).le)
    have hm' : Measurable[⨆ m, G m] φ := by
      let : MeasurableSpace X := ⨆ m, G m
      refine measurable_pi_iff.mpr fun j => ?_
      exact
        ((measurable_pi_apply (⟨j, Nat.lt_succ_self j⟩ : Fin (j+1))).comp
          (hG (j+1))).mono (le_iSup G _) le_rfl
    exact le_antisymm (iSup_le hle) ((hmφ.measurableEmbedding hinj).comap_eq.symm.le.trans
      hm'.comap_le)
  have hb (m : ℕ) : ksEntropyPartition T (symbol μ (hw m)) ≤ D := by
    apply ball_cost ht (hw m) _ hm
    filter_upwards [ae_all_iff.mpr (fun j : Fin m => hc j)] with x hx
    filter_upwards [eventually_all.mpr hx] with n hn y hy i hi
    exact funext fun j => hn j y hy i hi
  have := Q.index_nonempty
  have hl := condEntropy_tendsto_iSup G hmono hle Q
  rw [hsup, condEntropy_eq_zero_of_ae_measurable le_rfl Q
    (fun i => le_eventuallyMeasurableSpace _ (Q.measurable i))] at hl
  have hlim := (tendsto_const_nhds (x := D)).add hl
  rw [add_zero] at hlim
  refine ge_of_tendsto hlim (Eventually.of_forall fun m => ?_)
  have h := ksEntropyPartition_le_add_condEntropy ht.toMeasurePreserving Q (symbol μ (hw m))
  rw [symbol_alg] at h
  exact h.trans (add_le_add (hb m) le_rfl)

/-- If every exponential rate buys arbitrarily precise finite-time
tracking, a finite exponential ball-mass cost forces zero entropy. -/
theorem ksEntropy_zero_of_slow (ht : Ergodic T μ)
    (hs : ∀ ε : ℝ, 0 < ε → ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, ∀ y ∈ ball x (Real.exp (-(n:ℝ)*ε)),
      ∀ j : ℕ, j ≤ n → dist (T^[j] x) (T^[j] y) ≤ Real.exp (-(n:ℝ)*(ε/2)))
    (hm : ∃ D : ℝ, 0 < D ∧ ∀ ε : ℝ, 0 < ε → ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (Real.exp (-(n:ℝ)*(D*ε))) ≤ μ (ball x (Real.exp (-(n:ℝ)*ε)))) :
    ksEntropy μ T = 0 := by
  obtain ⟨D, hD, hm⟩ := hm
  refine le_antisymm (iSup_le fun m => iSup_le fun Q => EReal.coe_nonpos.mpr ?_)
    (ksEntropy_nonneg ht.toMeasurePreserving)
  by_contra! hpos
  let ε := ksEntropyPartition T Q / D / 2
  have hε : 0 < ε := by unfold ε; positivity
  have hle := ksEntropyPartition_le_of_tracking ht hε (hs ε hε) (hm ε hε) Q
  unfold ε at hle
  rw [← mul_div_assoc, mul_div_cancel₀ _ hD.ne'] at hle
  exact (half_lt_self hpos).not_ge hle

end LedrappierYoung
