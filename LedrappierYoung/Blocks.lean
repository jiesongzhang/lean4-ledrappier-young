import LedrappierYoung.Likelihood
import SmoothDynamicsErgodic.RectangleRate
import ProductGeometry

/-!
# Conditional masses of finite observations

The alphabet may vary with time. The comparison below costs a polynomial
factor independent of the cardinalities. This allows an arbitrary number of
intermediate observation horizons in the dimension argument.
-/

open MeasureTheory ProbabilityTheory Filter Set
open SmoothDynamics.ConditionalTower SmoothDynamics.ConditionalPlaques
open SmoothDynamics.GrowthTransport
open scoped Topology

namespace LedrappierYoung

/-- A finite observation at one time horizon. -/
structure Block (X : Type) [MeasurableSpace X] where
  I : Type
  finite : Fintype I
  space : MeasurableSpace I
  standard : @StandardBorelSpace I space
  read : X → I
  meas : @Measurable X I _ space read

attribute [instance] Block.finite Block.space Block.standard

namespace Block
variable {X : Type} [mX : MeasurableSpace X]

def pair (U V : Block X) : Block X :=
  ⟨U.I × V.I, inferInstance, inferInstance, inferInstance, fun x => (U.read x, V.read x),
    U.meas.prodMk V.meas⟩

def cell (U : Block X) (x : X) : Set X := {y | U.read y = U.read x}

theorem pair_cell (U V : Block X) (x : X) :
    (U.pair V).cell x = U.cell x ∩ V.cell x := by
  ext y
  simp [pair, cell]

/-- U gives at most the information in V. -/
def Coarser (U V : Block X) : Prop := Function.FactorsThrough U.read V.read

theorem Coarser.alg {U V : Block X} (h : U.Coarser V) :
    U.space.comap U.read ≤ V.space.comap V.read := by
  rintro _ ⟨s, _, rfl⟩
  refine ⟨V.read '' (U.read ⁻¹' s), (Set.to_countable _).measurableSet, ?_⟩
  ext x
  exact ⟨fun ⟨_, hy, he⟩ => show U.read x ∈ s from (h he) ▸ (show U.read _ ∈ s from hy),
    fun hx => ⟨x, hx, rfl⟩⟩

theorem Coarser.left {U V : Block X} (h : U.Coarser V) (x : X) :
    (U.pair V).cell x = V.cell x := by
  rw [pair_cell]
  exact inter_eq_right.mpr fun _ hy => h hy

variable {Y : Type} [mY : MeasurableSpace Y] (a : X → Y)

def together (U : Block X) (x : X) := (a x, U.read x)

theorem together_meas (ha : Measurable a) (U : Block X) : Measurable (U.together a) :=
  ha.prodMk U.meas

abbrev info (U : Block X) := MeasurableSpace.comap (U.together a) inferInstance

theorem info_eq (U : Block X) : U.info a = mY.comap a ⊔ U.space.comap U.read :=
  MeasurableSpace.comap_prodMk _ _

variable [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

noncomputable def mass (μ : Measure X) [IsProbabilityMeasure μ] (U : Block X) (x : X) : ℝ :=
  (law μ a x).real (U.cell x)

theorem mass_nonneg (U : Block X) (x : X) : 0 ≤ U.mass a μ x := measureReal_nonneg

variable [StandardBorelSpace Y] {a}

theorem chain (ha : Measurable a) (U V : Block X) :
    ∀ᵐ x ∂μ, (U.pair V).mass a μ x =
      U.mass a μ x * (condExpKernel μ (U.info a) x).real (V.cell x) := by
  have hle : mY.comap a ≤ U.info a := by rw [info_eq]; exact le_sup_left
  filter_upwards [ae_same_label (μ := μ) ha,
    ae_real_inter_fiber (μ := μ) (a := a) (together_meas a ha U) hle] with x hx ht
  have he : {y | U.together a y = U.together a x} =ᵐ[law μ a x] U.cell x := by
    filter_upwards [hx] with y hy
    simp [together, cell, hy]
  have hv : MeasurableSet (V.cell x) := V.meas (measurableSet_singleton _)
  specialize ht (V.cell x) hv
  rw [measureReal_congr he] at ht
  refine Eq.trans ?_ ht
  apply measureReal_congr
  rw [pair_cell]
  filter_upwards [he] with y hy
  exact and_comm.trans (and_congr_right fun _ => hy.symm)

/-- Revealing V in place of U cannot make the observed W exponentially
less likely along a typical orbit. The product form avoids division by zero. -/
theorem compare (ha : Measurable a) {U V : ℕ → Block X}
    (h : ∀ n, (U n).Coarser (V n)) (W : ℕ → Block X) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop,
      ((U n).pair (W n)).mass a μ x * (V n).mass a μ x ≤
        ((n : ℝ) + 1)^2 * (((V n).pair (W n)).mass a μ x * (U n).mass a μ x) := by
  have hl := ae_likelihood (μ := μ) (I := fun n => (W n).I) (p := fun n => (W n).read)
    (fun n i => (W n).meas (measurableSet_singleton i))
    (A := fun n => (U n).info a) (B := fun n => (V n).info a)
    (fun n => by rw [info_eq, info_eq]; exact sup_le_sup le_rfl (h n).alg)
    (fun n => (together_meas a ha _).comap_le)
  filter_upwards [hl, ae_all_iff.mpr fun n => chain (μ := μ) ha (U n) (W n),
    ae_all_iff.mpr fun n => chain (μ := μ) ha (V n) (W n)] with x hx hu hv
  filter_upwards [hx] with n hn
  rw [hu n, hv n]
  have h' := mul_le_mul_of_nonneg_left hn
    (mul_nonneg (mass_nonneg (μ := μ) a (U n) x) (mass_nonneg (μ := μ) a (V n) x))
  unfold cell
  convert h' using 1 <;> ring

end Block
end LedrappierYoung
