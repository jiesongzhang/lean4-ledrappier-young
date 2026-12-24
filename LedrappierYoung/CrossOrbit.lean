import LedrappierYoung.SequencePicard

/-!
# A boundary value problem for a sequence of cross maps

The first component of a step sets the next horizontal variable. The
second sets the current vertical variable. The horizontal value at time
zero is prescribed, which makes the fixed point an intersection with a
transversal. All equations hold simultaneously on a measurable domain.
-/

open MeasureTheory

namespace LedrappierYoung

variable {X S V : Type} [MeasurableSpace X]
    [NormedAddCommGroup S] [NormedAddCommGroup V]

private def assemble (s : S) (p : ℕ → S × V) : ℕ → S × V
  | 0 => (s, (p 0).2)
  | n+1 => ((p n).1, (p (n+1)).2)

omit [NormedAddCommGroup S] [NormedAddCommGroup V] in
private theorem assemble_eq {s : S} {p u : ℕ → S × V} :
    assemble s p = u ↔ (u 0).1 = s ∧ ∀ n, p n = ((u (n+1)).1, (u n).2) := by
  constructor
  · rintro rfl
    refine ⟨rfl, ?_⟩
    rintro (_ | n) <;> rfl
  · rintro ⟨h0, h⟩
    funext n
    cases n with
    | zero => simp [assemble, h, ← h0]
    | succ n => simp [assemble, h]

variable [CompleteSpace S] [CompleteSpace V] [MeasurableSpace S] [MeasurableSpace V]
    [BorelSpace S] [BorelSpace V] [SecondCountableTopology S] [SecondCountableTopology V]

/-- If the two outputs are jointly contracting on unit inputs, every
horizontal boundary condition in the unit ball has a unique solution
there. The outputs at different times can be unrelated maps. -/
theorem cross_orbit {A : Set X} (hA : MeasurableSet A)
    (P : X → ℕ → S × V → S × V → S × V) (s : X → S) (hs : Measurable s)
    (hm : ∀ (n : ℕ) (u v : X → S × V), Measurable u → Measurable v →
      Measurable fun x => P x n (u x) (v x))
    (hb : ∀ x ∈ A, ‖s x‖ ≤ 1)
    (hz : ∀ x ∈ A, ∀ n, P x n 0 0 = 0)
    (hc : ∀ x ∈ A, ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
      ∀ (n : ℕ) (u v u' v' : S × V), ‖u‖ ≤ 1 → ‖u'‖ ≤ 1 →
        ∀ d : ℝ, 0 ≤ d → dist u u' ≤ d → dist v v' ≤ d →
          dist (P x n u v) (P x n u' v') ≤ q * d) :
    ∃ w : X → ℕ → S × V, (∀ n, Measurable fun x => w x n) ∧
      ∀ x ∈ A, (∀ n, ‖w x n‖ ≤ 1) ∧ (w x 0).1 = s x ∧
        (∀ n, P x n (w x n) (w x (n+1)) = ((w x (n+1)).1, (w x n).2)) ∧
        ∀ v : ℕ → S × V, (∀ n, ‖v n‖ ≤ 1) → (v 0).1 = s x →
          (∀ n, P x n (v n) (v (n+1)) = ((v (n+1)).1, (v n).2)) → v = w x := by
  let p (x : X) (u : ℕ → S × V) (n : ℕ) := P x n (u n) (u (n+1))
  let Φ (x : X) (u : ℕ → S × V) := assemble (s x) (p x u)
  have hm' (u : X → ℕ → S × V) (hu : ∀ n, Measurable fun x => u x n) :
      ∀ n, Measurable fun x => Φ x (u x) n := by
    have hp (n) : Measurable fun x => p x (u x) n := hm n _ _ (hu n) (hu (n+1))
    rintro (_ | n)
    · exact hs.prodMk (hp 0).snd
    · exact (hp n).fst.prodMk (hp (n+1)).snd
  have hb' (x) (hx : x ∈ A) (u : ℕ → S × V) (hu : ∀ n, ‖u n‖ ≤ 1) :
      ∀ n, ‖Φ x u n‖ ≤ 1 := by
    obtain ⟨q, _, hq, h⟩ := hc x hx
    have hp (n) : ‖p x u n‖ ≤ 1 := by
      have h' := h n (u n) (u (n+1)) 0 0 (hu n) (by simp) 1 zero_le_one
        (by simpa using hu n) (by simpa using hu (n+1))
      rw [hz x hx, dist_zero_right, mul_one] at h'
      exact h'.trans hq.le
    rintro (_ | n)
    · simp only [Φ, assemble, Prod.norm_def]
      exact max_le (hb _ hx) ((norm_snd_le _).trans (hp _))
    · simp only [Φ, assemble, Prod.norm_def]
      exact max_le ((norm_fst_le _).trans (hp _)) ((norm_snd_le _).trans (hp _))
  obtain ⟨w, hw, hw'⟩ := sequence_picard hA Φ hm' hb' (by
    intro x hx
    obtain ⟨q, hq, hq', h⟩ := hc x hx
    refine ⟨q, hq, hq', ?_⟩
    intro u v hu hv d hd hdist
    have hp (n) : dist (p x u n) (p x v n) ≤ q * d :=
      h n _ _ _ _ (hu n) (hv n) _ hd (hdist n) (hdist (n+1))
    simp only [Prod.dist_eq, max_le_iff] at hp
    rintro (_ | n)
    · simp only [Φ, assemble, Prod.dist_eq]
      exact max_le (by simpa using mul_nonneg hq hd) (hp 0).2
    · simp only [Φ, assemble, Prod.dist_eq]
      exact max_le (hp n).1 (hp (n+1)).2)
  refine ⟨w, hw, fun x hx => ?_⟩
  obtain ⟨hbw, hfix, huniq⟩ := hw' x hx
  obtain ⟨h0, h⟩ := assemble_eq.mp hfix
  exact ⟨hbw, h0, h, fun v hv hv0 hv' => huniq _ hv (assemble_eq.mpr ⟨hv0, hv'⟩)⟩

end LedrappierYoung
