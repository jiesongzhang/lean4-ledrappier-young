import LedrappierYoung.PaddedGrid
import Mathlib.Topology.MetricSpace.Ultra.Basic

/-!
# Finite measurable partitions with a choice of padding

A mesh consists of a fixed number of finite partitions at each scale.
All cells have controlled diameter. For every centre at least one of
the partitions keeps its whole ball together. The useful partition may
depend on the centre and scale.
-/

open MeasureTheory Metric Set
open scoped NNReal

namespace LedrappierYoung

/-- Uniformly many choices of partition suffice at all positive scales. -/
def HasMesh (X : Type) [MetricSpace X] [MeasurableSpace X] : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ r : ℕ → ℝ, (∀ n, 0 < r n) →
    ∃ D : Fin k → ℕ → Block X,
      (∀ i n x y, (D i n).read x = (D i n).read y → dist x y ≤ C * r n) ∧
      (∀ n x, ∃ i, ∀ y, dist y x < r n → (D i n).read y = (D i n).read x)

namespace HasMesh

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Pull back shifted grids after normalizing a bounded bi-Lipschitz image.
The number of choices depends only on the dimension. -/
theorem of_bilipschitz {m : ℕ} {π : X → Fin m → ℝ} {K J : ℝ≥0}
    (hl : LipschitzWith K π) (ha : AntilipschitzWith J π)
    (hb : Bornology.IsBounded (range π)) : HasMesh X := by
  obtain ⟨R, hR, hπ⟩ := hb.exists_pos_norm_le
  let f (x : X) := R⁻¹ • π x
  have hm : Measurable f := hl.continuous.measurable.const_smul R⁻¹
  have hf (x : X) : ‖f x‖ ≤ 1 := by
    rw [show f x = R⁻¹ • π x from rfl, norm_smul, norm_inv, Real.norm_of_nonneg hR.le,
      inv_mul_le_iff₀ hR, mul_one]
    exact hπ _ (mem_range_self x)
  have hd (x y : X) : dist (f x) (f y) = R⁻¹ * dist (π x) (π y) := by
    unfold f
    rw [dist_smul₀, norm_inv, Real.norm_of_nonneg hR.le]
  let e := Fintype.equivFin (Fin m → Bool)
  refine ⟨(J + 1 : ℝ) * (8 * (K + 1 : ℝ)), by positivity,
    Fintype.card (Fin m → Bool), fun r hr => ?_⟩
  let s (n : ℕ) := R⁻¹ * (8 * ((K + 1 : ℝ) * r n))
  have hs (n : ℕ) : 0 < s n := by
    have := hr n
    unfold s
    positivity
  obtain ⟨Q, hQ, hpad, _⟩ := padded_grid hm hf hs
  refine ⟨fun i => Q (e.symm i), ?_, ?_⟩
  · intro i n x y hxy
    have h := hQ (e.symm i) n x y hxy
    rw [hd] at h
    have h' := le_of_mul_le_mul_left h (inv_pos.mpr hR)
    rw [mul_assoc, mul_assoc]
    exact (ha.le_mul_dist x y).trans (mul_le_mul (by simp) h' dist_nonneg (by positivity))
  · intro n x
    obtain ⟨i, hi⟩ := hpad n x
    obtain ⟨j, rfl⟩ := e.symm.surjective i
    refine ⟨j, fun y hy => ?_⟩
    apply hi
    rw [hd, show s n / 8 = R⁻¹ * ((K + 1 : ℝ) * r n) by unfold s; ring]
    apply mul_lt_mul_of_pos_left _ (inv_pos.mpr hR)
    exact (hl.dist_le_mul y x).trans_lt ((mul_le_mul_of_nonneg_right
      (show (K : ℝ) ≤ K + 1 by simp) dist_nonneg).trans_lt
        (mul_lt_mul_of_pos_left hy (by positivity)))

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
/-- The max metric on a product preserves the ultrametric inequality. -/
theorem ultra_prod {Y : Type} [MetricSpace Y] [IsUltrametricDist X] [IsUltrametricDist Y] :
    IsUltrametricDist (X × Y) := by
  constructor
  intro x y z
  simp only [Prod.dist_eq]
  exact max_le ((dist_triangle_max x.1 y.1 z.1).trans (max_le_max (le_max_left _ _)
    (le_max_left _ _))) ((dist_triangle_max x.2 y.2 z.2).trans
      (max_le_max (le_max_right _ _) (le_max_right _ _)))

/-- Record membership in each ball of a finite collection. -/
private noncomputable def balls {s : Set X} (hs : s.Finite) (t : ℝ) : Block X := by
  classical
  letI := hs.fintype
  exact ⟨s → Bool, inferInstance, inferInstance, inferInstance,
    fun x c => if dist x c.val < t then true else false,
    Measurable.of_eval fun c => Measurable.ite
      (measurableSet_ball (x := c.val) (ε := t)) measurable_const measurable_const⟩

private theorem balls_eq {s : Set X} (hs : s.Finite) {t : ℝ} {x y : X} :
    (balls hs t).read x = (balls hs t).read y ↔
      ∀ z ∈ s, (dist x z < t ↔ dist y z < t) := by
  classical
  simp [balls, funext_iff, Subtype.forall]

/-- A single partition suffices on a compact ultrametric space. -/
theorem of_ultra [CompactSpace X] [IsUltrametricDist X] : HasMesh X := by
  refine ⟨1, zero_lt_one, 1, fun r hr => ?_⟩
  choose s _ hs hc using fun n => (isCompact_univ (X := X)).finite_cover_balls (hr n)
  refine ⟨fun _ n => balls (hs n) (r n), ?_, ?_⟩
  · intro _ n x y h
    obtain ⟨z, hz, hx⟩ := mem_iUnion₂.mp (hc n (mem_univ x))
    have hy := ((balls_eq (hs n)).mp h z hz).mp hx
    rw [one_mul]
    exact (dist_triangle_max x z y).trans (max_le (mem_ball.mp hx).le
      ((dist_comm z y).trans_le hy.le))
  · intro n x
    refine ⟨0, fun y hy => (balls_eq (hs n)).mpr fun z _ => ?_⟩
    simpa only [mem_ball, dist_comm z] using
      (show z ∈ ball y (r n) ↔ z ∈ ball x (r n) by
        rw [IsUltrametricDist.ball_eq_of_mem (mem_ball.mpr hy)])

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
private theorem finite_net [CompactSpace X] {R : ℝ} (hR : 0 < R) :
    ∃ s : Set X, s.Finite ∧ s.Pairwise (fun u v => R < dist u v) ∧
      ∀ x, ∃ z ∈ s, dist x z < 2 * R := by
  obtain ⟨t, _, ht, hc⟩ := (isCompact_univ (X := X)).finite_cover_balls hR
  let A := {s : Set X | s ⊆ t ∧ s.Pairwise (fun u v => R < dist u v)}
  have ha : A.Finite := ht.powerset.subset fun _ hs => hs.1
  obtain ⟨s, ⟨hst, hs⟩, hm⟩ := ha.exists_maximal ⟨∅, empty_subset _, pairwise_empty _⟩
  refine ⟨s, ht.subset hst, hs, fun x => ?_⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hc (mem_univ x))
  have hle : ∃ z ∈ s, dist y z ≤ R := by
    by_contra! hn
    have hmem : insert y s ∈ A := by
      refine ⟨insert_subset hy hst, pairwise_insert.mpr ⟨hs, fun z hz _ => ?_⟩⟩
      exact ⟨hn z hz, (hn z hz).trans_eq (dist_comm y z)⟩
    have hys : y ∈ s := hm hmem (subset_insert _ _) (mem_insert _ _)
    exact (hn y hys).not_ge ((dist_self _).trans_le hR.le)
  obtain ⟨z, hz, hyz⟩ := hle
  exact ⟨z, hz, (dist_triangle x y z).trans_lt (by linarith [mem_ball.mp hxy])⟩

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
/-- Three successive halvings cover a ball of radius `4 * R` by balls of
radius `R / 2`. No two points of an `R`-separated set fit in one such ball. -/
private theorem packing {N : ℕ}
    (hd : ∀ (x : X) (ρ : ℝ), 0 < ρ → ∃ c : Fin N → X,
      ∀ y, dist y x < ρ → ∃ i, dist y (c i) < ρ / 2)
    (x : X) {R : ℝ} (hR : 0 < R) {s : Set X} (hs : s.Pairwise (fun u v => R < dist u v))
    {k : ℕ} (z : Fin k → X) (hz : ∀ i, z i ∈ s) (hball : ∀ i, dist x (z i) < 4 * R)
    (hi : Function.Injective z) : k ≤ Fintype.card (Fin N × Fin N × Fin N) := by
  obtain ⟨a, ha⟩ := hd x (4 * R) (by positivity)
  choose b hb using fun i => hd (a i) (4 * R / 2) (by positivity)
  choose c hc using fun i j => hd (b i j) (4 * R / 2 / 2) (by positivity)
  let p (t : Fin N × Fin N × Fin N) := c t.1 t.2.1 t.2.2
  have hp (l : Fin k) : ∃ t, dist (z l) (p t) < R / 2 := by
    obtain ⟨i, hi⟩ := ha (z l) ((dist_comm _ _).trans_lt (hball l))
    obtain ⟨j, hj⟩ := hb i (z l) hi
    obtain ⟨u, hu⟩ := hc i j (z l) hj
    exact ⟨(i, j, u), hu.trans_eq (by ring)⟩
  choose f hf using hp
  have hinj : Function.Injective f := by
    intro i j he
    by_contra hij
    have h := hf i
    rw [he] at h
    linarith only [hs (hz i) (hz j) (hi.ne hij), dist_triangle_right (z i) (z j) (p (f j)),
      h, hf j]
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hinj

/-- Compact doubling spaces admit a mesh. At each scale take a finite
separated net and test membership in balls around its points. Each nearby
net point can spoil at most one of the proposed radii at a given centre.
The packing estimate leaves at least one radius with a clear boundary. -/
theorem of_doubling [CompactSpace X] {N : ℕ}
    (hd : ∀ (x : X) (ρ : ℝ), 0 < ρ → ∃ c : Fin N → X,
      ∀ y, dist y x < ρ → ∃ i, dist y (c i) < ρ / 2) : HasMesh X := by
  let k := Fintype.card (Fin N × Fin N × Fin N) + 1
  have hk : 0 < k := Nat.succ_pos _
  refine ⟨12 * k, by positivity, k, fun r hr => ?_⟩
  let R (n : ℕ) := 2 * (k : ℝ) * r n
  have hR (n : ℕ) : 0 < R n := mul_pos (by positivity) (hr n)
  let t (i : Fin k) (n : ℕ) := 2 * R n + 2 * (i.val : ℝ) * r n
  have hlo (i : Fin k) (n : ℕ) : 2 * R n ≤ t i n :=
    le_add_of_nonneg_right (mul_nonneg (by positivity) (hr n).le)
  have hhi (i : Fin k) (n : ℕ) : t i n + r n ≤ 3 * R n := by
    have hi : (i.val : ℝ) + 1 ≤ k := by exact_mod_cast i.isLt
    unfold t R
    linarith only [mul_le_mul_of_nonneg_right hi (hr n).le, hr n]
  choose s hs hsep hcover using fun n => finite_net (X := X) (hR n)
  refine ⟨fun i n => balls (hs n) (t i n), ?_, ?_⟩
  · intro i n x y hxy
    obtain ⟨z, hz, hx⟩ := hcover n x
    have hy := ((balls_eq (hs n)).mp hxy z hz).mp (hx.trans_le (hlo i n))
    have he : 12 * (k : ℝ) * r n = 6 * R n := by unfold R; ring
    linarith only [dist_triangle_right x y z, hx, hy, hhi i n, hR n, hr n, he]
  · intro n x
    have hgap : ∃ i, ∀ z ∈ s n, r n ≤ |dist x z - t i n| := by
      by_contra! hn
      choose z hz hz' using hn
      have hball (i : Fin k) : dist x (z i) < 4 * R n := by
        linarith only [(abs_lt.mp (hz' i)).2, hhi i n, hR n]
      have hinc : StrictMono (fun i => dist x (z i)) := by
        intro i j hij
        have hij' : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast Fin.lt_def.mp hij
        have hi := (abs_lt.mp (hz' i)).2
        have hj := (abs_lt.mp (hz' j)).1
        unfold t at hi hj
        linarith only [hi, hj, mul_le_mul_of_nonneg_right hij' (hr n).le]
      have hinj : Function.Injective z :=
        fun _ _ he => hinc.injective (congrArg (dist x) he)
      exact (Nat.not_succ_le_self _) (packing hd x (hR n) (hsep n) z hz hball hinj)
    obtain ⟨i, hi⟩ := hgap
    refine ⟨i, fun y hy => (balls_eq (hs n)).mpr fun z hz => ?_⟩
    have hxy := abs_lt.mp ((abs_dist_sub_le y x z).trans_lt hy)
    rcases le_abs.mp (hi z hz) with h | h <;> constructor <;>
      intro h' <;> linarith only [hxy, h, h', hr n]

end HasMesh
end LedrappierYoung
