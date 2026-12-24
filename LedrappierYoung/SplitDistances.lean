import LedrappierYoung.ThreeCones
import LedrappierYoung.SplitStep
import SmoothDynamics.FastLeaves

/-!
# Ambient distances from three-block chart estimates

Membership in a fast leaf gives the weighted limit in the moving charts.
The three-component cone estimate then controls the full backward chord.
If the first chart components agree initially, the middle component gives
a reverse estimate with the chart distortion absorbed in the exponent.
-/

open Filter SmoothDynamics.FastLeaves
open scoped Topology

namespace LedrappierYoung

variable {X S W U : Type} [MetricSpace X] [NormedAddCommGroup S] [NormedAddCommGroup W]
    [NormedAddCommGroup U] [NormedSpace ℝ W] [NormedSpace ℝ U]

/-- For two orbits of the chart maps, the upper distance estimate holds on
the whole leaf and the lower one on the initial transverse section. -/
theorem split_distances {T : X ≃ X} {x y : X}
    {F : ℕ → S × W × U → S × W × U} {B : ℕ → (W × U) →L[ℝ] (W × U)}
    {K : ℕ → Set (S × W × U)} {z w : ℕ → S × W × U} {a b r t η κ R C τ : ℝ}
    (ha : τ < a) (hab : a + η ≤ b - η) (hbr : b - η < r)
    (hη : 0 ≤ η) (ht : t = τ - η) (hc : 1 ≤ C)
    (hs : ∀ n, SplitStep (F n) (B n) (K n) r (b - η) (a + η) t κ R)
    (hz : ∀ n, z n ∈ K n) (hw : ∀ n, w n ∈ K n)
    (hz' : ∀ n, F n (z n) = z (n + 1)) (hw' : ∀ n, F n (w n) = w (n + 1))
    (h1 : ∀ n, dist (z n) (w n) ≤ C * scale η n * dist (T.symm^[n] x) (T.symm^[n] y))
    (h2 : ∀ n, dist (T.symm^[n] x) (T.symm^[n] y) ≤ C * scale η n * dist (z n) (w n))
    (hleaf : y ∈ leaf T τ x) :
    (∀ n, dist (T.symm^[n] x) (T.symm^[n] y) ≤ C * scale (-a) n * dist (z 0) (w 0)) ∧
    ((z 0).1 = (w 0).1 → dist (z 0) (w 0) = dist (z 0).2.1 (w 0).2.1 ∧
      ∀ n, dist (z 0).2.1 (w 0).2.1 ≤ C * scale b n * dist (T.symm^[n] x) (T.symm^[n] y)) := by
  have hlim : Tendsto (fun n => scale t n * dist (z n) (w n)) atTop (𝓝 0) := by
    have h := (weighted_dist_tendsto_zero hleaf).const_mul C
    rw [mul_zero] at h
    refine squeeze_zero (fun n => mul_nonneg (scale_pos _ _).le dist_nonneg) ?_ h
    intro n
    refine (mul_le_mul_of_nonneg_left (h1 n) (scale_pos _ _).le).trans_eq ?_
    rw [← mul_assoc, mul_left_comm (scale t n), scale, scale, ← Real.exp_add, ht,
      show (n : ℝ) * (τ - η) + n * η = τ * n by ring, mul_assoc]
  have hchart :
      (∀ n, dist (z n) (w n) ≤ dist (z 0) (w 0) * scale (-(a + η)) n) ∧
      (dist (z 0).1 (w 0).1 = 0 → dist (z 0) (w 0) = dist (z 0).2.1 (w 0).2.1 ∧
        ∀ n, dist (z 0).2.1 (w 0).2.1 ≤ scale (b - η) n * dist (z n) (w n)) := by
    simp only [Prod.dist_eq] at hlim ⊢
    refine three_cones (s := fun n => dist (z n).1 (w n).1)
      (w := fun n => dist (z n).2.1 (w n).2.1) (u := fun n => dist (z n).2.2 (w n).2.2)
      (show t < a + η by linarith only [ha, ht, hη]) hab hbr
      (fun _ => dist_nonneg) (fun _ => dist_nonneg) (fun _ => dist_nonneg) ?_ ?_ ?_ ?_ hlim
    · intro n
      simpa only [hz' n, hw' n, Prod.dist_eq] using (hs n).fast _ (hz n) _ (hw n)
    · intro n
      simpa only [hz' n, hw' n, Prod.dist_eq] using (hs n).middle _ (hz n) _ (hw n)
    · intro n hn
      obtain ⟨h₁, h₂⟩ := max_le_iff.mp hn
      have hd : dist (z n) (w n) ≤ dist (z n).2.1 (w n).2.1 := by
        rw [Prod.dist_eq, Prod.dist_eq]
        exact max_le h₁ (max_le le_rfl h₂)
      simpa only [hz' n, hw' n] using (hs n).lower _ (hz n) _ (hw n) hd
    · intro n hn
      have hd : dist (z n) (w n) ≤ dist (z n).2.2 (w n).2.2 := by
        rw [Prod.dist_eq, Prod.dist_eq, ← max_assoc]
        exact max_le hn le_rfl
      simpa only [hz' n, hw' n] using (hs n).slow _ (hz n) _ (hw n) hd
  constructor
  · intro n
    refine (h2 n).trans ((mul_le_mul_of_nonneg_left (hchart.1 n)
      (mul_nonneg (zero_le_one.trans hc) (scale_pos _ _).le)).trans_eq ?_)
    rw [mul_comm (dist _ _), ← mul_assoc, mul_assoc C, scale, scale, scale, ← Real.exp_add,
      show (n : ℝ) * η + n * -(a + η) = n * -a by ring]
  · intro h0
    obtain ⟨he, hlow⟩ := hchart.2 (dist_eq_zero.mpr h0)
    refine ⟨he, fun n => (hlow n).trans
      ((mul_le_mul_of_nonneg_left (h1 n) (scale_pos _ _).le).trans_eq ?_)⟩
    rw [← mul_assoc, mul_left_comm (scale (b - η) n), scale, scale, scale, ← Real.exp_add,
      show (n : ℝ) * (b - η) + n * η = n * b by ring]

end LedrappierYoung
