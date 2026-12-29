import LedrappierYoung.SpectralDisks

/-!
# Disks including the selected Lyapunov space

To construct a plaque through level `i`, use the sum through `i` as
the fast block and leave the middle block empty. Its growth constraints
are vacuous, so an auxiliary rate in the spectral gap suffices even
when no positive exponent follows `i`.
-/

open Metric Filter MeasureTheory ErgodicTheory
open scoped Topology Matrix.Norms.L2Operator

namespace LedrappierYoung.RegularSplitting

variable {X : Type} [MeasurableSpace X] [MetricSpace X] {μ : Measure X}
    {d k : ℕ} {T : X ≃ᵐ X} {A : X → Matrix (Fin d) (Fin d) ℝ}
    {U : Set X} {lam : Fin k → ℝ} {rank : Finset (Fin k) → ℕ}
    {E : Fin k → X → Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    {D : X → Set X} {p : X → X → EuclideanSpace ℝ (Fin d)}
    {f : X → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {K B M α τ t u v : ℝ}

local notation "mat" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)

omit [MeasurableSpace X] in
/-- The distortion in reading the chart is absorbed by the difference
between the prescribed decay rate and the graph weight. -/
theorem near_chart_tube {S : X → X} (hi : Continuous S)
    {C D θ g : ℝ} (hC : 0 < C) (hD : 0 < D) (hv : g + θ < v) (x : X) :
    ∀ᶠ y in 𝓝 x, (∀ n : ℕ, dist (S^[n] x) (S^[n] y) ≤ D * scale (-v) n) →
      ∀ n : ℕ, C * scale θ n * dist (S^[n] x) (S^[n] y) ≤ scale (-g) n := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (eventually_mul_scale_lt (mul_pos hC hD) (show θ + -v < -g by linarith only [hv]))
  have hfin : ∀ᶠ y in 𝓝 x, ∀ n ∈ Finset.range N,
      C * scale θ n * dist (S^[n] x) (S^[n] y) < scale (-g) n := by
    refine (eventually_all_finset _).mpr fun n _ => ?_
    exact (continuous_const.mul (continuous_const.dist (hi.iterate n))).continuousAt.eventually
      (gt_mem_nhds (by simpa using scale_pos (-g) n))
  filter_upwards [hfin] with y hy h n
  rcases lt_or_ge n N with hn | hn
  · exact (hy n (Finset.mem_range.mpr hn)).le
  refine (mul_le_mul_of_nonneg_left (h n) (mul_pos hC (scale_pos _ _)).le).trans ?_
  rw [mul_mul_mul_comm, scale, scale, ← Real.exp_add, ← mul_add]
  exact (hN n hn).le

local notation "Mdl" I:max => EuclideanSpace ℝ (Fin (rank I))

/-- Common spectral data for the metric and differentiable disk constructions.
The middle band is empty. Its auxiliary rate gives a gap on either side. -/
theorem inclusive_preparation (R : RegularSplitting μ T A U k lam E rank)
    (hk : 1 ≤ K) (hK : ∀ x ∈ U, ‖A x‖ ≤ K ∧ ‖(A x)⁻¹‖ ≤ K)
    (P : AmbientCharts T.toEquiv U D p f B)
    (F : AmbientDerivative U f (fun x => mat (backwardGen A T x)) M α)
    (i : Fin k) (hslow : ∀ j > i, lam j < τ) (h₁ : max 0 τ < t) (h₂ : t < v) (h₃ : v < lam i) :
    let I := Finset.Iic i
    let J : Finset (Fin k) := ∅
    let N := Finset.Ioi i
    ∃ (G : X → EuclideanSpace ℝ (Fin d) →L[ℝ] (Mdl I × Mdl J × Mdl N))
      (C : X → ℝ) (c σ b ξ χ ν a a' η g k₀ δ ε θ : ℝ),
      (∀ x ∈ U, Function.RightInverse (G x) (R.assembly I J N x)) ∧
      (∀ x ∈ U, ‖R.assembly I J N x‖ ≤ 3) ∧
      Nonempty (BlockGrowth T.toEquiv U (R.step I) c σ K) ∧
      Nonempty (BlockGrowth T.toEquiv U (R.step J) (-χ) 0 K) ∧
      Nonempty (BlockGrowth T.toEquiv U (R.step N) b ξ K) ∧
      c + σ < -v ∧ -ν < b - ξ ∧
      MovingChart.DerivativeMargins τ a χ a' t v ν η g k₀ δ ε ∧
      0 ≤ g ∧ 0 < θ ∧ θ < η ∧ g + θ < v ∧ 3 * θ / 2 < v ∧
      RawCharts T.toEquiv U D (fun x y => G x (p x y))
        (fun x w => G (T.symm x) (f x (R.assembly I J N x w)))
        (R.step J) (R.step N) C (3 * B) (θ / 2) ∧
      VariableDerivative T.toEquiv U
        (fun x w => G (T.symm x) (f x (R.assembly I J N x w)))
        (R.step I) (R.step J) (R.step N) (fun x => max 1 ‖G x‖)
        (3 * M * (3 : ℝ) ^ α) α := by
  intro I J N
  have hIJ : Disjoint I J := by simp [J]
  have hIN : Disjoint I N := Finset.disjoint_left.mpr fun _ h h' =>
    (Finset.mem_Ioi.mp h').not_ge (Finset.mem_Iic.mp h)
  have hJN : Disjoint J N := by simp [J]
  have ht₀ : I ∪ J ∪ N = Finset.univ := by
    ext j
    simp only [I, J, N, Finset.union_empty, Finset.mem_union, Finset.mem_Iic,
      Finset.mem_Ioi, Finset.mem_univ, iff_true]
    exact le_or_gt j i
  obtain ⟨G, hm, hi, hL, hang, hd⟩ := R.coordinates I J N hIJ hIN hJN ht₀
  obtain ⟨χ, hχ, hχt⟩ := exists_between h₁
  obtain ⟨hpos, hτ⟩ := max_lt_iff.mp hχ
  obtain ⟨a, ha, ha'⟩ := exists_between hτ
  obtain ⟨a', hb, hb'⟩ := exists_between hχt
  obtain ⟨c, σ, l, hs₁, hr₁, hf, hl⟩ := upper_band I lam (t := v) fun j hj =>
    h₃.trans_le (R.strict.antitone (Finset.mem_Iic.mp hj))
  obtain ⟨b, ξ, ν, hs₂, hr₂, hsl, hν⟩ := slower_interval hslow
  have GS := R.growth I hk hK hs₁ hr₁
  have GW := R.growth (c := -χ) (σ := 0) J hk hK le_rfl (by simp [J])
  have GV := R.growth N hk hK hs₂ hr₂
  have hc := P.transfer (R.assembly_measurable I J N) hm hi R.inv hL hang
    (R.symm_measurable J) (R.symm_measurable N)
  let Q (x : X) := mat (A (T.symm x))
  let B₀ (x : X) := mat (backwardGen A T x)
  have hQ (x : X) (_ : x ∈ U) :
      Function.LeftInverse (Q x) (B₀ x) ∧ Function.RightInverse (Q x) (B₀ x) :=
    ⟨matrix_right ((R.band J).det _), matrix_left ((R.band J).det _)⟩
  have hm₀ (x : X) (hx : x ∈ U) : ‖B₀ x‖ ≤ K ∧ ‖Q x‖ ≤ K := by
    simp only [B₀, backwardGen, Q, Matrix.l2_opNorm_toEuclideanCLM]
    exact (hK _ ((R.band J).past hx)).symm
  have hcost := diagonal_cost hm hi R.inv hQ hm₀ hd GS GW GV
  obtain ⟨η, g, k₀, δ, ε, hmargin⟩ :=
    MovingChart.band_rate_margins hν ha ha' hb hb' h₂
  have hg : 0 ≤ g := by linarith only [hmargin.gain, hmargin.loss_pos, hpos, hχt]
  have hgv : g < v := by
    have hkv := Real.exp_lt_exp.mp
      ((lt_add_of_pos_right (Real.exp (-v)) hmargin.error_pos).trans_le hmargin.fast)
    exact hmargin.weight_gap.trans (neg_lt_neg_iff.mp hkv)
  obtain ⟨θ, hθ, hθ'⟩ :=
    exists_between (lt_min hmargin.loss_pos (half_pos (sub_pos.mpr hgv)))
  obtain ⟨hθη, hθv⟩ := lt_min_iff.mp hθ'
  have hθg : g + θ < v := by linarith only [hθ, hθv]
  obtain ⟨C, H⟩ := hc (θ / 2) (half_pos hθ)
  exact ⟨G, C, c, σ, b, ξ, χ, ν, a, a', η, g, k₀, δ, ε, θ, fun x hx => (hi x hx).2, hL,
    ⟨GS⟩, ⟨GW⟩, ⟨GV⟩, hf.trans (neg_lt_neg hl), hsl, hmargin, hg, hθ, hθη, hθg,
    by linarith only [hθv, hg, hθ], H, F.transfer hcost hL hd⟩

/-- A bi-Lipschitz disk of the full rank through the selected exponent.
Its entire unit ball contracts backwards at any prescribed positive
rate strictly within the gap. On each family with a common faster
bound, the disk contains a neighbourhood of its centre. -/
theorem inclusive_disk [IsProbabilityMeasure μ] (R : RegularSplitting μ T A U k lam E rank)
    (ht : Ergodic T μ) (hk : 1 ≤ K) (hK : ∀ x ∈ U, ‖A x‖ ≤ K ∧ ‖(A x)⁻¹‖ ≤ K)
    (P : AmbientCharts T.toEquiv U D p f B)
    (F : AmbientDerivative U f (fun x => mat (backwardGen A T x)) M α)
    (hu : 0 < u) (hs : u ≤ 1) (hball : ∀ x ∈ U, closedBall x u ⊆ D x)
    (hiT : Continuous T.symm)
    (i : Fin k) (hslow : ∀ j > i, lam j < τ) (h₁ : max 0 τ < t) (h₂ : t < v) (h₃ : v < lam i) :
    ∀ᵐ x ∂μ, ∃ (j : EuclideanSpace ℝ (Fin (rank (Finset.Iic i))) → X) (C : ℝ),
      j 0 = x ∧
      (∀ s, ‖s‖ ≤ 1 → ∀ n : ℕ,
        dist (T.symm^[n] x) (T.symm^[n] (j s)) ≤ 3 * B * scale (-t) n) ∧
      (∀ s, ‖s‖ ≤ 1 → ∀ u, ‖u‖ ≤ 1 → dist s u ≤ C * dist (j s) (j u) ∧
        dist (j s) (j u) ≤ 3 * B * dist s u) ∧
      ∀ D : ℝ, 0 < D → ∀ᶠ y in 𝓝 x,
        (∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] y) ≤ D * scale (-v) n) →
        ∃ s, ‖s‖ ≤ 1 ∧ j s = y := by
  obtain ⟨G, C, c, σ, b, ξ, χ, ν, a, a', η, g, k₀, δ, ε, θ, _, _, ⟨GS⟩, ⟨GW⟩, ⟨GV⟩,
    hf, hsl, hmargin, hg, hθ, hθη, hθg, hv, H, hder⟩ :=
    R.inclusive_preparation hk hK P F i hslow h₁ h₂ h₃
  obtain ⟨Y, r, hY, hYm, hfull, hinv, hr, hp, hsmall, hbound, hj, hself, charts⟩ :=
    H.construct_domains hder ht.toMeasurePreserving
      (ht.toMeasurePreserving.symm T) R.set R.full R.inv GS GW GV hf
      hsl hmargin.band_pos hmargin.error_pos (half_lt_self hθ)
  obtain ⟨L, _, haL, hD, hdomain⟩ :=
    charts Y id Eq hYm measurable_id (fun _ h => h) hself (fun _ _ _ _ h => h)
  have hA := haL g hg
  have hE := MovingChart.Estimates.of_derivative hmargin hD
  obtain ⟨_, hpρ, huρ, hjρ⟩ := metricRadius_bounds (ζ := 3 * θ / 2)
    P.size hu hr hp hsmall (fun x => (hj x).trans (by linarith))
  filter_upwards [hfull] with x hx
  obtain ⟨j, hj, hdec, hbi, hstay⟩ := (hA.increase hθη.le).disk hE hmargin.gain hx
  let c := 4 / r x ^ 2 * C x
  have hcp : 0 < c := zero_lt_one.trans_le (hA.size.trans (hA.distortion x))
  refine ⟨j, c, hj, hdec, hbi, ?_⟩
  intro b hb
  filter_upwards [tracks_near_of_decay (T := T.toEquiv) hiT hpρ hjρ hv hb x,
    near_chart_tube hiT hcp hb hθg x] with y hy hy' hdist
  have hfol := P.follows_of_tracks hball hs hY hinv hp hbound huρ hx (hy hdist)
  have hins : L.Inside T.toEquiv x y :=
    fun n => hdomain x hx n _ (hfol n).1 (hfol n).2
  refine (hstay y).mp ⟨hins, fun n => mem_closedBall.mpr ?_⟩
  rw [dist_comm]
  exact (hA.read_bound _ hx n _ (hA.native _ hx n) _ (hins n)).trans (hy' hdist n)

end LedrappierYoung.RegularSplitting
