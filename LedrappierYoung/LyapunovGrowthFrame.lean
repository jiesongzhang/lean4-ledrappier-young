import LedrappierYoung.LyapunovGrowth
import LedrappierYoung.GramFrame

/-!
# Realizing the Lyapunov norm on a moving subspace

The image of the block at time `k` need not be the initial block. Matching
orthonormal bases identifies each image with the initial block without
changing its contribution to the Gram form.
-/

namespace LedrappierYoung

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem transport_block (V : Submodule ℝ E) (L : E →L[ℝ] E)
    (hL : Function.Injective L) :
    ∃ Q : V →L[ℝ] V, ∀ v w : V, inner ℝ (Q v) (Q w) = inner ℝ (L v) (L w) := by
  let P := (L.domRestrict V).toLinearMap
  have hinj : Function.Injective P := fun _ _ h => Subtype.ext (hL h)
  let e := LinearEquiv.ofInjective P hinj
  let J := (stdOrthonormalBasis ℝ (LinearMap.range P)).equiv (stdOrthonormalBasis ℝ V)
    (finCongr e.finrank_eq.symm)
  refine ⟨(e.trans J.toLinearEquiv).toContinuousLinearEquiv.toContinuousLinearMap, ?_⟩
  exact fun v w => J.inner_map_map (e v) (e w)

/-- The Gram form on a block is realized by an automorphism of that block,
even when the ambient operators carry it to different subspaces. -/
theorem exists_lyap_block_frame_inner {c δ : ℝ} (V : Submodule ℝ E)
    (P : ℤ → E →L[ℝ] E) (h₀ : P 0 = ContinuousLinearMap.id ℝ E)
    (hinj : ∀ k, Function.Injective (P k))
    (hs : ∀ v ∈ V, Summable fun k : ℤ => ‖lyapWeight c δ k • P k v‖ ^ 2) :
    ∃ F : V ≃L[ℝ] V, ∀ v w : V, inner ℝ (F v) (F w) =
      ∑' k : ℤ, inner ℝ (lyapWeight c δ k • P k v) (lyapWeight c δ k • P k w) := by
  have ht (k : ℤ) : ∃ Q : V →L[ℝ] V, (k = 0 → Q = ContinuousLinearMap.id ℝ V) ∧
      ∀ v w : V, inner ℝ (Q v) (Q w) = inner ℝ (P k v) (P k w) := by
    by_cases hk : k = 0
    · refine ⟨ContinuousLinearMap.id ℝ V, fun _ => rfl, ?_⟩
      rw [hk, h₀]
      exact fun v w => V.coe_inner v w
    · obtain ⟨Q, hQ⟩ := transport_block V (P k) (hinj k)
      exact ⟨Q, fun he => (hk he).elim, hQ⟩
  choose Q hQ₀ hQ using ht
  let D := fun k : ℤ => lyapWeight c δ k • Q k
  have hd₀ : D 0 = ContinuousLinearMap.id ℝ V := by simp [D, hQ₀ 0 rfl]
  have hinner (k : ℤ) (v w : V) : inner ℝ (D k v) (D k w) =
      inner ℝ (lyapWeight c δ k • P k v) (lyapWeight c δ k • P k w) := by
    simp only [D, smul_apply, real_inner_smul_left, real_inner_smul_right, hQ]
  have hd (v : V) : Summable fun k => ‖D k v‖ ^ 2 := by
    refine (hs v v.property).congr fun k => ?_
    simpa only [real_inner_self_eq_norm_sq] using (hinner k v v).symm
  obtain ⟨F, hF⟩ := exists_gram_frame_inner D hd₀ hd
  exact ⟨F, fun v w => (hF v w).trans (tsum_congr fun k => hinner k v w)⟩

/-- The weighted sum of squared ambient norms is a squared norm in
linear coordinates on the initial subspace. -/
theorem exists_lyap_block_frame {c δ : ℝ} (V : Submodule ℝ E)
    (P : ℤ → E →L[ℝ] E) (h₀ : P 0 = ContinuousLinearMap.id ℝ E)
    (hinj : ∀ k, Function.Injective (P k))
    (hs : ∀ v ∈ V, Summable fun k : ℤ => ‖lyapWeight c δ k • P k v‖ ^ 2) :
    ∃ F : V ≃L[ℝ] V, ∀ v : V, ‖F v‖ ^ 2 =
      ∑' k : ℤ, ‖lyapWeight c δ k • P k v‖ ^ 2 := by
  obtain ⟨F, hF⟩ := exists_lyap_block_frame_inner V P h₀ hinj hs
  exact ⟨F, fun v => by simpa only [real_inner_self_eq_norm_sq] using hF v v⟩

end LedrappierYoung
