# What the Lean statements say about the Ledrappier–Young formulas

Reviewed against the two 1985 papers on 29 December 2026.
[Proof snapshot](https://github.com/jiesongzhang/lean4-ledrappier-young/tree/dc78ce3c0bebc3283dddd1f51cfe70f00e736070) ·
[Lean build and axiom audit](https://github.com/jiesongzhang/lean4-ledrappier-young/actions/runs/52530890679)

This is an AI-assisted comparison of statements and definitions. The links identify
what Lean proves. The mathematical comparisons below explain where a translation
to the notation of the papers still needs a proof. There is no claim of external
peer review.

| Question | Lean result | Scope |
| --- | --- | --- |
| When is the Ruelle bound attained? | [`ledrappier_young_pesin_C2`](LedrappierYoung/PesinFormula.lean) | Arbitrary invariant probability, with a global partition and a criterion for every label satisfying `UnstablePartition`. |
| Can one use entire atoms and open leaf neighbourhoods? | [`VolumeFlag.exists_plaqueSubordinate` and `VolumeFlag.pesin_iff_all_plaqueSubordinate`](LedrappierYoung/PlaqueSubordinate.lean) | For a fixed ergodic spectrum, an increasing representative at each positive level and the universal coordinate criterion at the last one. |
| What are the entropy increments? | [`UnstableFlag.step` and `UnstableFlag.total`](LedrappierYoung/RiemannianFormula.lean) in [`ledrappier_young_volume_C2`](LedrappierYoung/VolumeFormula.lean) | Ergodic, both time directions, using one-step conditional entropy and exact conditional dimension. |
| What can be integrated across components? | [`IntegratedFormula`](LedrappierYoung/ComponentFormula.lean) and [`ledrappier_young_integrated_C2`](LedrappierYoung/AllMeasures.lean) | The common weighted entropy sum. The individual dimension increments are chosen within each component. |

## Inputs and objects

* **Manifold.** The C² entry points take a diffeomorphism and an invariant
  Borel probability on a compact finite-dimensional Riemannian manifold without
  boundary. The flag theorem assumes ergodicity. Zero exponents and zero entropy
  are allowed. A finite metric together with mathlib's
  [Riemannian compatibility](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Riemannian/Basic.lean#L71-L81)
  forces path connectedness, since the
  [infimum over paths](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Riemannian/PathELength.lean#L206-L209)
  would otherwise be infinite. The C¹ entry points use
  [`ChartHolder`](LedrappierYoung/PairDerivative.lean), a local derivative
  estimate in source and target charts with a common positive exponent.
* **Spectrum.** [`tangentNorm`](https://github.com/jiesongzhang/lean4-smooth-dynamics/blob/99e1b8347d9fc008fee1f16cffbc23622464620f/SmoothDynamicsErgodic/Orbit.lean#L66-L68)
  measures the derivative of the actual iterate. [`HasRate`](https://github.com/jiesongzhang/lean4-smooth-dynamics/blob/99e1b8347d9fc008fee1f16cffbc23622464620f/SmoothDynamics/GrowthTransport.lean#L33-L35)
  requires eventual positivity and a logarithmic limit.
  [`TangentRates`](LedrappierYoung/TangentRates.lean) tests membership by the
  forward and backward rates and requires an internal direct sum.
  [`TangentSpectrum`](LedrappierYoung/RiemannianFormula.lean) adds strict
  ordering, equivariance and constant ranks on an invariant conull set.
  [`volume_formula`](LedrappierYoung/VolumeFormula.lean) constructs the
  splitting. The convenience theorem `ledrappier_young_partI_C2` accepts a
  supplied realization, while the main existence statements require none.
* **Conditional probabilities.** A [`Label`](InvariantGraphs/Partitions.lean)
  is a measurable map into a standard Borel space. Its law is the conditional
  expectation kernel given the pullback σ-algebra. `Label.disintegration`
  and `Label.constant` give disintegration and constancy on fibres.
  Part I §1.3 works with the completed space. Countably many separating
  sets there admit Borel versions agreeing on a common conull set.
  This observation alone gives no control of the discarded points inside
  a leaf neighbourhood.

## Part I · Equality and conditional measures

[Definitions 1.4.1–1.4.2 and Theorem A](https://math.nyu.edu/~lsy/papers/metric-entropy-part1.pdf#page=6)
use measurable partitions whose atoms at typical centres lie wholly in the
unstable leaf and contain an open neighbourhood in its intrinsic topology.
The universal quantifier is over such partitions.

For a regular centre, [`LeafGeometry.gap`](LedrappierYoung/LeafGeometry.lean)
identifies the [strong leaf](LedrappierYoung/GapLeaf.lean) with the strict
backward contraction test at every rate in the spectral gap. At the last
positive level every smaller positive rate is in that gap. Taking the union
over these cutoffs recovers exponential backward asymptoticity.

### Which points are quantified?

| Predicate | Containment | Interior |
| --- | --- | --- |
| [`PlaqueSubordinate`](LedrappierYoung/PlaqueSubordinate.lean) | Every point of a typical atom | All points of an open parameter neighbourhood. `all_charts` transfers this to every admissible full-rank plaque at the centre. |
| [`StronglySubordinate`](LedrappierYoung/StrongPartition.lean) | Points in a common conull set | The trace of a plaque neighbourhood on that set. |
| [`UnstablePartition`](LedrappierYoung/GlobalPartition.lean) | Backward-asymptotic conditional pairs and componentwise [local containment](LedrappierYoung/LeafPartition.lean) | A weighted backward-distance test on a conull set of each relevant component. |

**Test case.** For a Dirac probability at a hyperbolic saddle fixed point,
the partition into singletons passes the relative neighbourhood test on the
one-point set of full measure. Its atom contains no open unstable interval
when the unstable rank is positive. This distinguishes the first two predicates
on a fixed representative. The entropy is zero and the positive exponent sum
is strictly positive, consistent with singular conditionals.

**A full representative for a fixed spectrum.** Choose two rates inside a single
gap. The [increasing grid](LedrappierYoung/IncreasingGrid.lean) places every
point of a typical atom in the slower leaf. Its interior test accepts every
point tracking the centre at the faster rate with sufficiently small prefactor.
A still faster [smooth plaque](LedrappierYoung/SmoothPlaque.lean) supplies this
estimate on a small open parameter ball. This proves existence at each level
separately, including arbitrarily narrow gaps. The constructed witnesses need
not be the nested labels in the original flag. At the last positive level
existence makes the converse using **every** such label nonvacuous.

**Reference measure.** [`StronglySubordinate.support`](LedrappierYoung/EntropyEquality.lean)
puts the conditional law on the strong leaf almost surely.
[`DiskExhaustion.ac_iff`](LedrappierYoung/PlaqueNullSets.lean) identifies the
Hausdorff null-set test with the Lebesgue null-set test in plaque coordinates.
The conclusion concerns absolute continuity, independent of a volume normalization.
No leafwise change-of-variables hypothesis is needed. A separately defined
immersed Riemannian atlas, positive regular densities and the Pinsker theorem
are outside these results.

**Arbitrary invariant probabilities.** [`PesinFormula`](LedrappierYoung/PesinFormula.lean)
constructs the dimension, a global increasing generating partition and an
integrable invariant positive Lyapunov sum (identified almost everywhere
within almost every component). Its equality test uses the original probability's
conditional law for each admissible global label. [`WholeUnstableAtoms`](LedrappierYoung/GlobalConstruction.lean)
gives whole-atom containment on components with a positive exponent.
The global construction selects its rate on componentwise conull sets.
Full open plaque interiors for this single partition remain a separate question.
On components without positive exponents the rank is zero, so the test
against zero-dimensional Hausdorff measure is automatic.

## Part II · Entropy and dimension

For an ergodic measure, write $\chi_1>\cdots>\chi_q>0$ for the positive
exponents and set $h_0=\delta_0=0$. The [flag](LedrappierYoung/RiemannianFormula.lean)
contains all three conclusions

$$
h_i-h_{i-1}=\chi_i(\delta_i-\delta_{i-1}),\qquad
0\leq\delta_i-\delta_{i-1}\leq\dim E_i,\qquad
h_q=h_\mu(f).
$$

Thus the weighted sum is the one in
[Theorem C′, §7.4](https://math.nyu.edu/~lsy/papers/metric-entropy-part2.pdf#page=6).
The following checks matter for its interpretation.

**Entropy.** [System entropy](https://github.com/marcmorningstar/lean4-ergodic-theory/blob/ae16fa3851e3ff46b64d05e3a2639662ece39863/ErgodicTheory/Entropy/KolmogorovSinai/System.lean#L59-L60)
is the supremum over finite measurable partitions of their
[iterated-join rates](https://github.com/marcmorningstar/lean4-ergodic-theory/blob/ae16fa3851e3ff46b64d05e3a2639662ece39863/ErgodicTheory/Entropy/KolmogorovSinai/Basic.lean#L222-L245).
[`PartialEntropy.value`](PartialEntropy.lean) uses finite observations of
$f^{-1}\xi$ conditional on $\xi$ for an increasing partition. The
[conditional Shannon entropy](https://github.com/marcmorningstar/lean4-ergodic-theory/blob/ae16fa3851e3ff46b64d05e3a2639662ece39863/ErgodicTheory/Entropy/Conditional/Basic.lean#L59-L65)
uses natural logarithms. [`OneStep.information` and `OneStep.rate`](Information.lean)
identify the mean log mass and the cylinder exponent.
By invariance this is the one-step convention in [§9](https://math.nyu.edu/~lsy/papers/metric-entropy-part2.pdf#page=17).
The double limit for intrinsic leaf Bowen balls in
[Proposition 7.2.1](https://math.nyu.edu/~lsy/papers/metric-entropy-part2.pdf#page=5)
is a separate assertion.

**Dimension.** [`Exact`](ConditionalDimension.lean) requires the
[small-ball limit](https://github.com/jiesongzhang/lean4-smooth-dynamics/blob/99e1b8347d9fc008fee1f16cffbc23622464620f/SmoothDynamics/LocalDimension.lean#L34-L36)
with eventual positivity, together with both Hausdorff dimensions of the
conditional law. The balls use the
[ambient metric](https://github.com/jiesongzhang/lean4-smooth-dynamics/blob/99e1b8347d9fc008fee1f16cffbc23622464620f/SmoothDynamics/LocalDimension.lean#L104-L106).
The [induction](LedrappierYoung/PartialFlag.lean) proves local dimension at
the base point for the constructed labels. [`VolumeLevel`](LedrappierYoung/VolumeFlag.lean)
transfers exact dimension to any strongly subordinate label.
The dimension constraint is independent of the entropy identity.

**Comparison with intrinsic balls (mathematical argument).** Fix a typical
conditional law $\nu$ on a leaf. On an open disk $D$ of positive mass in the
countable exhaustion, [`SmoothPlaque.exact_coordinates`](LedrappierYoung/PlaqueCoordinates.lean)
gives the same exponent for the normalized restriction in coordinates.
For the induced Riemannian path metric on the leaf, the image of a line segment
has length bounded by the Lipschitz constant times its parameter length.
The inverse Lipschitz bound then gives a constant $C_D$ with

$$
\nu(D\cap B_{\rm amb}(y,r/C_D))\leq
\nu(B_{\rm leaf}(y,r))\leq \nu(B_{\rm amb}(y,r)),\qquad y\in D.
$$

Both outer terms have exponent $\delta_i$ for $\nu$-almost every $y$ in
$D$. Countably many disks suffice. This argument requires the compatible
intrinsic leaf metric. The Lean results stop at the plaque and coordinate
statements. One cannot simply identify ambient and intrinsic balls on a
recurrent immersed leaf.

**Nonergodic quantifiers.** [Theorem C, §7.5](https://math.nyu.edu/~lsy/papers/metric-entropy-part2.pdf#page=9)
requires measurable functions $\gamma_i(x)$ on the domains where each
positive level exists. [`IntegratedFormula`](LedrappierYoung/ComponentFormula.lean)
gives an invariant integrable scalar $h(x)$ and the identity
$h_\mu(f)=\int h(x)\,d\mu(x)$. For almost every component, `RealizesSum`
supplies witnesses expressing $h(x)$ as a weighted sum in both time directions.
The witnesses occur **inside** the almost-everywhere quantifier.
Integrability of the total does not give measurable choices of each increment.
The conclusion also concerns conditional dimensions, without an assertion of
exact dimensionality of the original probability in the ambient manifold.

## How to check the scope

Run the [build and audit](README.md#build-and-audit) and inspect these declarations
in a Lean file. The [audit](test/Axioms.lean) checks transitive axiom dependencies.
It cannot by itself establish equivalence of two mathematical definitions.

```lean
import LedrappierYoung

#print LedrappierYoung.PlaqueSubordinate
#check LedrappierYoung.VolumeFlag.exists_plaqueSubordinate
#check LedrappierYoung.VolumeFlag.pesin_iff_all_plaqueSubordinate
#print LedrappierYoung.UnstablePartition
#print LedrappierYoung.PesinFormula
#print LedrappierYoung.UnstableFlag
#print LedrappierYoung.IntegratedFormula
#print LedrappierYoung.RealizesSum
```

The original papers appeared in *Annals of Mathematics* **122** (1985),
[Part I, 509–539](https://doi.org/10.2307/1971328) and
[Part II, 540–574](https://doi.org/10.2307/1971329).
