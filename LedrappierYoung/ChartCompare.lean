import LedrappierYoung.ChartCost
import LedrappierYoung.FastPartition
import LedrappierYoung.Mesh
import LedrappierYoung.BallSandwich
import LedrappierYoung.BlockDensity
import LedrappierYoung.WindowBound

/-!
# From transverse coordinates to both relative mass inequalities

On the chosen measurable piece, the outer ambient cell covers the word
cell on the plaque. An inner ambient cell bridges the metric ball and
the restriction to this piece. The transverse mesh is slightly finer,
so its code permits prediction along the whole orbit segment. Having only
finitely many grids to choose from at each scale gives simultaneous
likelihood estimates, including for grids selected after seeing the centre.
-/

open MeasureTheory Filter Set Metric InvariantGraphs ErgodicTheory.Entropy
open SmoothDynamics.GrowthTransport SmoothDynamicsErgodic
open SmoothDynamics.ConditionalPlaques InvariantGraphs.RateBridge

namespace LedrappierYoung

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {T : X ≃ X}
    {L F : Label X} {m : ℕ} {χ : ℝ}

/-- Inside the initial label the next n labels are exactly one word. -/
theorem names_iff (ht : Measurable T) (P : Block X)
    (hstep : ∀ x y, L.l (T x) = L.l (T y) ↔ P.read x = P.read y ∧ L.l x = L.l y)
    {x y : X} (h : L.l y = L.l x) (n : ℕ) :
    y ∈ (names ht P n).cell x ↔ L.l (T^[n] y) = L.l (T^[n] x) := by
  induction n with
  | zero => exact ⟨fun _ => h, fun _ => funext fun i => Fin.elim0 i⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hstep, ← ih]
    constructor
    · intro he
      exact ⟨congrFun he (Fin.last n), funext fun i => congrFun he i.castSucc⟩
    · rintro ⟨hl, he⟩
      funext j
      exact Fin.lastCases hl (fun i => congrFun he i) j

variable [MetricSpace X]

/-- An outer size estimate only. The refined atom can be arbitrarily thin
in the fast directions. -/
def Shrinks (μ : Measure X) (T : X ≃ X) (L : Label X) (χ : ℝ) : Prop :=
  ∀ ε > 0, ∀ᵐ x ∂μ, ∀ᶠ n in atTop, ∀ y,
    L.l (T^[n] y) = L.l (T^[n] x) → dist y x < scale (-χ+ε) n

/-- It suffices to control diameters after restricting both points to one
of countably many measurable sets. The sets may depend on the tolerance. -/
def ShrinksOnPieces (μ : Measure X) (T : X ≃ X) (L : Label X) (χ : ℝ) : Prop :=
  ∀ ε > 0, ∃ V : ℕ → Set X, (∀ i, MeasurableSet (V i)) ∧
    ∀ᵐ x ∂μ, ∃ i, x ∈ V i ∧ ∀ᶠ n in atTop, ∀ y ∈ V i,
      L.l (T^[n] y) = L.l (T^[n] x) → dist y x < scale (-χ+ε) n

theorem Shrinks.onPieces (H : Shrinks μ T L χ) : ShrinksOnPieces μ T L χ := by
  intro ε he
  refine ⟨fun _ => univ, fun _ => MeasurableSet.univ, ?_⟩
  filter_upwards [H ε he] with x hx
  exact ⟨0, mem_univ _, hx.mono fun _ h y _ => h y⟩

variable [StandardBorelSpace X] [IsProbabilityMeasure μ]

/-- A geometric criterion for the relative mass comparison. The only
information rate used as input is that of the common word given F. -/
theorem WindowBound.relative (H : WindowBound μ T L F m χ) (ht : Ergodic T μ)
    (hmesh : HasMesh X) (hsh : ShrinksOnPieces μ T L χ) (hlf : L.alg ≤ F.alg)
    (P : Block X) (hstep : ∀ x y, L.l (T x) = L.l (T y) ↔ P.read x = P.read y ∧ L.l x = L.l y)
    (hf : ∀ᵐ x ∂μ, HasRate (fun n => (names ht.measurable P n).mass F.l μ x)
      (-condEntropy μ F.alg (symbolPartition μ P.meas).cells)) :
    ∀ᵐ x ∂μ, Relative χ (fun t => (law μ F.l x).real (ball x t))
      (fun t => (law μ L.l x).real (ball x t))
      (fun n => (names ht.measurable P n).mass F.l μ x)
      (fun n => (names ht.measurable P n).mass L.l μ x) := by
  apply ae_relative_of_slack
  intro ε hε
  let W := names ht.measurable P
  let a := -χ + ε / 2
  let b := -χ - 3 * ε / 4
  obtain ⟨p, _, _, G, K, hg, hK, hadapt⟩ := H (-b) (by unfold b; linarith)
  obtain ⟨V, hV, hshr⟩ := hsh _ (half_pos hε)
  obtain ⟨C, hc, k, hd⟩ := hmesh
  obtain ⟨D, hD, hball⟩ := hd (scale a) (scale_pos a)
  obtain ⟨J, hJ, hinner⟩ := hd (scale (-χ - ε)) (scale_pos _)
  obtain ⟨S, hS, hpad, hconst⟩ :=
    padded_grid G.measurable G.bounded (scale_pos (-p))
  have hs (i n) : (S i n).info L.l ≤ F.alg := by
    rw [Block.info_eq]
    exact sup_le hlf (Fast.algebra_le (S i n).meas F.meas
      fun x y he => hconst i n x y (hg x y he))
  have hlo := ae_all_iff.mpr fun i => Block.lower_ratio (μ := μ) hlf W (D i)
  have hhi := ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
    Block.upper_ratio (μ := μ) (D i) (S j) (hs j)
  have hw := ae_all_iff.mpr fun j =>
    G.cell_cost ht P hstep hf (S j) (hS j) (half_pos hε)
  have hwV := ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
    Block.density (μ := μ) L W ((hV i).inter (hK j))
  have hjV := ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr fun t =>
    Block.density (μ := μ) L (J t) ((hV i).inter (hK j))
  have hpoly := polynomial_loss_rate.mul polynomial_loss_rate
  have hcost := rate_le_scale (hpoly.mul (scale_rate (ε / 2)))
    (show 0 + 0 + ε / 2 < ε by linarith)
  filter_upwards [hlo, hhi, hw, hwV, hjV, hshr, hadapt, ae_same_label (μ := μ) L.meas]
    with x hlow hhigh hweight hwd hjd hsmall hx hl
  obtain ⟨u, hu, htube⟩ := hsmall
  obtain ⟨v, hv, hπ⟩ := hx
  have hmem : x ∈ V u ∩ K v := ⟨hu, hv⟩
  have h1 := eventually_mul_scale_lt hc (show a < -χ + ε by unfold a; linarith)
  have h3 := eventually_mul_scale_lt hc (show -χ - ε < b by unfold b; linarith)
  have h4 := rate_le_scale (scale_rate b) (show b < a by unfold b a; linarith)
  filter_upwards [eventually_all.mpr hlow, eventually_all.mpr fun i =>
    eventually_all.mpr (hhigh i), eventually_all.mpr hweight, htube, h1, hπ, h3, h4,
    rate_le_scale hpoly (show 0 + 0 < ε by simpa), hcost, hwd u v hmem,
    eventually_all.mpr fun t => hjd u v t hmem]
    with n hn hn' hn'' htn hd₁ hπn hd₃ hd₄ hc₁ hc₂ hw' hj'
  obtain ⟨i, hi⟩ := hball n x
  obtain ⟨j, hj⟩ := hpad n x
  obtain ⟨t, ht'⟩ := hinner n x
  have hJ' (y) (hy : y ∈ (J t n).cell x) : dist y x < scale b n :=
    (hJ t n y x hy).trans_lt hd₃
  apply ball_sandwich (D := D i n) (S := S j n) (P := W n) (J := J t n) hl _ _ _ _ _
    hw' (hj' t) (sq_nonneg _) hc₁ hc₂ (hn i) (hn' i j) (hn'' j)
  · exact fun y hy => ht' y (mem_ball.mp hy)
  · exact fun y hy => hi y ((hJ' y hy).trans_le hd₄)
  · exact fun y hy => mem_ball.mpr ((hD i n y x hy).trans_lt hd₁)
  · exact fun y hy h hy' => hi y (htn y hy'.1 ((names_iff ht.measurable P hstep hy n).mp h))
  · intro y hy h hy'
    apply hj
    exact hπn y hy'.2 hy (by rw [neg_neg]; exact (hJ' y h).le)

/-- The one-step Hölder criterion as a special case. -/
theorem HolderBound.relative (H : HolderBound μ T L F m χ) (ht : Ergodic T μ)
    (hχ : 0 < χ) (hmesh : HasMesh X) (hsh : ShrinksOnPieces μ T L χ) (hlf : L.alg ≤ F.alg)
    (P : Block X) (hstep : ∀ x y, L.l (T x) = L.l (T y) ↔ P.read x = P.read y ∧ L.l x = L.l y)
    (hf : ∀ᵐ x ∂μ, HasRate (fun n => (names ht.measurable P n).mass F.l μ x)
      (-condEntropy μ F.alg (symbolPartition μ P.meas).cells)) :
    ∀ᵐ x ∂μ, Relative χ (fun t => (law μ F.l x).real (ball x t))
      (fun t => (law μ L.l x).real (ball x t))
      (fun n => (names ht.measurable P n).mass F.l μ x)
      (fun n => (names ht.measurable P n).mass L.l μ x) := by
  exact (H.windows ht (fun x y h => ((hstep x y).mp h).2) hχ).relative ht hmesh hsh hlf P hstep hf

end LedrappierYoung
