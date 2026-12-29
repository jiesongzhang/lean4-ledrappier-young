# Ledrappier–Young in Lean 4

[![Lean](https://github.com/jiesongzhang/lean4-ledrappier-young/actions/workflows/lean.yml/badge.svg?branch=ly%2Fsmooth-plaques)](https://github.com/jiesongzhang/lean4-ledrappier-young/actions/workflows/lean.yml)

[Comparison with the 1985 papers](SEMANTICS.md) · [Checked proof snapshot](https://github.com/jiesongzhang/lean4-ledrappier-young/tree/dc78ce3c0bebc3283dddd1f51cfe70f00e736070) · [Verification log](https://github.com/jiesongzhang/lean4-ledrappier-young/actions/runs/52530890679)

## All tangent spectra in every finite dimension

Let $f$ be a C² diffeomorphism of a compact connected Riemannian manifold
without boundary. The following theorems impose no restriction on the
Lyapunov spectrum or entropy.

| Invariant probability | Theorem | Conclusion |
| --- | --- | --- |
| Arbitrary | [ledrappier_young_pesin_C2](LedrappierYoung/PesinFormula.lean) | Integrated entropy equality iff absolute continuity for the original probability, with a constructed global partition |
| Ergodic | [ledrappier_young_volume_C2](LedrappierYoung/VolumeFormula.lean) | Both volume flags, disk exhaustions and the absolute continuity dichotomy at every positive level |
| Ergodic | [VolumeFlag.exists_plaqueSubordinate](LedrappierYoung/PlaqueSubordinate.lean) | An increasing partition with whole-atom containment and an open plaque neighbourhood at each positive level, chosen separately |
| Ergodic | [VolumeFlag.pesin_iff_all_plaqueSubordinate](LedrappierYoung/PlaqueSubordinate.lean) | Entropy equality iff every such partition at the last positive level has absolutely continuous conditional laws in plaque coordinates |
| Ergodic | [ledrappier_young_partI_C2](LedrappierYoung/VolumeFormula.lean) | Entropy equality iff unstable absolute continuity for any realization of the tangent spectrum |
| Arbitrary | [ledrappier_young_volume_integrated_C2](LedrappierYoung/IntegratedVolume.lean) | Integrated Ruelle bound with equality iff almost every ergodic component has unstable absolute continuity |

The [strong partition](LedrappierYoung/StrongFormula.lean) and
[smooth plaque](LedrappierYoung/SmoothFormula.lean) theorems isolate
the geometric conclusions. For the entropy and dimension sums alone
see [AllSpectra](LedrappierYoung/AllSpectra.lean) in the ergodic case
and [AllMeasures](LedrappierYoung/AllMeasures.lean) for arbitrary
invariant probabilities.

For C¹ diffeomorphisms with locally Hölder derivative in charts, use
[ledrappier_young_pesin](LedrappierYoung/PesinFormula.lean) and
[ledrappier_young_volume](LedrappierYoung/VolumeFormula.lean).

```lean
import LedrappierYoung

#check LedrappierYoung.ledrappier_young_pesin_C2
#print LedrappierYoung.PesinFormula
#print LedrappierYoung.UnstablePartition
#check LedrappierYoung.ledrappier_young_volume_C2
#print LedrappierYoung.VolumeLevel
#check LedrappierYoung.VolumeFlag.pesin_iff_plaque_ac
#print LedrappierYoung.PlaqueSubordinate
#check LedrappierYoung.VolumeFlag.exists_plaqueSubordinate
#check LedrappierYoung.VolumeFlag.pesin_iff_all_plaqueSubordinate
#print LedrappierYoung.StronglySubordinate
#check LedrappierYoung.ledrappier_young_smooth_integrated_C2
#print LedrappierYoung.SmoothPlaque
#print LedrappierYoung.SmoothAtom
#check LedrappierYoung.ksEntropy_eq_lintegral_components
```

For an ergodic measure, the proof constructs the tangent spectrum and an
[unstable flag](LedrappierYoung/RiemannianFormula.lean) in each time
direction. Write $\chi_1>\cdots>\chi_q>0$ for the distinct positive rates.
The conditional laws have exact dimensions $\delta_i$. With
$h_0=\delta_0=0$, the partial entropies satisfy

$$
\begin{aligned}
h_i-h_{i-1} &= \chi_i(\delta_i-\delta_{i-1}), &
0 &\le \delta_i-\delta_{i-1}\le \dim E_i, \\
h_\mu(f) &= \sum_{i=1}^q \chi_i(\delta_i-\delta_{i-1}).
\end{aligned}
$$

### Entropy equality and leaf volume

Let $m_i=\dim F_i$ and $b_i=\sum_{j\le i}\chi_j\dim E_j$. For every
positive level and every strongly subordinate label $Q$, the same
[volume flag](LedrappierYoung/VolumeFlag.lean) gives

$$
h_i=b_i
\quad\Longleftrightarrow\quad
\delta_i=m_i
\quad\Longleftrightarrow\quad
\mu_x^Q\ll\mathcal H^{m_i}\quad\text{for almost every }x.
$$

If $h_i<b_i$, the conditional laws are **mutually singular** with
$\mathcal H^{m_i}$ almost everywhere. In particular this is a dichotomy
on each ergodic component. Taking the last positive level gives
[Pesin's entropy formula and its converse](LedrappierYoung/EntropyEquality.lean).
When there is no positive exponent, both sums vanish and the
[unstable absolute continuity condition](LedrappierYoung/UnstableAC.lean)
is vacuous.

The reference measure is the ambient Hausdorff measure restricted to
the strong leaf. An [increasing exhaustion](LedrappierYoung/GlobalLeaf.lean)
by C¹ disks covers the entire leaf of a typical centre, including its
points outside the regular set. The disks give the
[same null sets as Lebesgue measure in leaf coordinates](LedrappierYoung/PlaqueNullSets.lean).
The [volume kernel](LedrappierYoung/GeometricVolume.lean) has positive,
σ-finite values and the full leaf has Hausdorff dimension $m_i$.

The implication from full dimension to absolute continuity uses dynamics.
Here are the steps in the proof of
[RegularSplitting.entropy_iff_ac](LedrappierYoung/BandSaturation.lean).

1. The integral of the [logarithmic band Jacobian](LedrappierYoung/BandJacobian.lean)
   $J_i$ is $b_i$. The proof uses the two time directions to obtain
   matching determinant bounds.
2. At equality, the logarithm of the one-step conditional mass plus
   $J_i$ has mean zero. A [return argument](LedrappierYoung/ZeroDrift.lean)
   gives arbitrarily late returns to a good block at which the conditional
   cylinder mass is at most $C(x)\exp(-S_nJ_i(x))$.
3. On the same returns, a [backward tube](LedrappierYoung/TubeLower.lean)
   in the leaf has volume at least $c(x)\exp(-S_nJ_i(x))$. The estimate
   uses [horizontal projections](LedrappierYoung/HorizontalVolume.lean),
   summable Hölder distortion of chords and telescoping
   [changes of frame](LedrappierYoung/NormalizedVolume.lean).
4. Disjoint cylinders give [disjoint tubes](LedrappierYoung/BackwardTube.lean)
   on the uniform block. A [packing estimate](LedrappierYoung/PackingAC.lean)
   proves absolute continuity on the constructed label.
   [Countable refinement](LedrappierYoung/LeafAC.lean) transfers it to
   other subordinate labels. The strict-deficit case follows from
   [exact dimension](LedrappierYoung/DimensionRigidity.lean).

This proof requires no assumed leafwise change of variables. The separate
[distortion density formula](LedrappierYoung/BandDensity.lean) has additional
hypotheses. The conclusions above concern absolute continuity. They do
not assert regularity of conditional densities or transverse holonomy.

### Differentiable plaques

In each time direction there is one invariant conull set $Y$ on which
all positive levels have the following description. Fix $x\in Y$, a
level $i$ and a rate $r<\chi_i$. Write $F_i(x)=\bigoplus_{k\le i}E_k(x)$.
There are $\max(0,r)<t<\chi_i$ and a map $j$ from the closed unit ball of
$\mathbb R^{\dim F_i(x)}$ to the manifold, with $j(0)=x$. The map is
bi-Lipschitz on the closed ball, C¹ on the open ball and satisfies

$$
\begin{aligned}
\operatorname{range} D_0j &= F_i(x),\\
d(f^{-n}j(s), f^{-n}j(u)) &\le B e^{-tn}\|s-u\|
\qquad(n\ge 0).
\end{aligned}
$$

For some $\rho>0$ and all $y\in Y\cap B(x,\rho)$, the flag label at
level $i$ agrees at $x,y$ exactly when $y$ is in this disk. The
derivative and contraction estimates concern the entire indicated
parameter domains. The restriction to $Y$ concerns the atom comparison.

1. [Normalize the split charts](LedrappierYoung/SmoothNormalization.lean)
   with the orbit of $x$ as reference. The derivative at the origin
   preserves the horizontal space at every time. [Lift the C¹ graph](LedrappierYoung/SmoothDisk.lean)
   from the Pesin package and transfer its pairwise tracking to the manifold.
2. [Undo the fixed chart](LedrappierYoung/SmoothAtlas.lean) and
   [identify the range](LedrappierYoung/HorizontalRange.lean) of the
   derivative using the selected tangent frame and the rank of the fast sum.
   The [resulting plaque](LedrappierYoung/SmoothPlaque.lean) captures all
   sufficiently close points with a common faster tracking bound.
3. [Compare with the atom](LedrappierYoung/SmoothAtom.lean) using the
   faster bound in one direction and weighted interior in the other.
   Take a countable sequence of rates approaching each exponent, then
   pass to the invariant core. This also gives local smooth representatives
   for any individual label passing the fast partition test.

[Comparing two local plaque descriptions](LedrappierYoung/PlaqueComparison.lean)
uses only their tracking and capture estimates. For each disk with rate
$t$, some $t<v<\chi_i$ works as follows. For each $C>0$, every sufficiently
nearby $y$ with $d(f^{-n}x,f^{-n}y)\le C e^{-vn}$ for all $n$ belongs to
the disk. Thus a sufficiently fast disk for the other partition lies
locally in the first one. Reversing the roles gives equality of the
local traces. `SmoothAtom.exact_dimension` transfers exact dimension to
the second partition without a common coding or an increasing hypothesis.

### Strong leaves and independence of the partition

The [strong formula](LedrappierYoung/StrongFormula.lean) uses the same
positive levels and labels as the smooth formula. At level $i$, put

$$
W^i(x)=\left\{y \mid
\limsup_{n\to\infty}\frac1n\log d(f^{-n}x,f^{-n}y)
\le -\chi_i\right\},
$$

including $x$ itself. In Lean this is expressed by testing every
positive rate strictly below $\chi_i$. A rate lies in the gap if it
is positive, strictly below $\chi_i$ and strictly above every slower
exponent. On one invariant conull set of centres, **every** cutoff in
the gap defines exactly $W^i(x)$ by a strict backward rate test. This
statement allows any second point on the manifold.

The proof projects two [plaque germs](LedrappierYoung/PlaqueGerm.lean)
onto a common tangent coordinate space and uses the inverse function
theorem. This turns containment of germs into equality. A
[recurrence argument](LedrappierYoung/RateUpgrade.lean) then propagates
an improved rate to every point passing the slower test. The recurrence
sets are defined by ambient distances, so the proof does not select
a measurable family of parametrizations.

[PlaqueSubordinate](LedrappierYoung/PlaqueSubordinate.lean) tests the entire
atom and an open plaque neighbourhood at almost every centre. For an ergodic
measure there is an increasing label of this kind at each positive level.
The [grid construction](LedrappierYoung/IncreasingGrid.lean) uses two
thresholds in the same spectral gap, however narrow. The slower test puts
the entire atom inside the leaf. A faster disk gives the interior estimate
after shrinking its parameter ball. These labels are chosen separately.
The universal absolute continuity criterion at the last positive level
therefore has witnesses even with this full neighbourhood requirement.

[StronglySubordinate](LedrappierYoung/StrongPartition.lean) tests a
measurable label on a common conull set. Each atom lies in $W^i(x)$
and contains a neighbourhood of $x$ in one C¹ bi-Lipschitz plaque
tangent to $F_i(x)$ with the pairwise estimate above at a rate in
the gap. [LeafGeometry](LedrappierYoung/LeafGeometry.lean) shows that
all such plaques give the same neighbourhoods. The constructed label
passes this test. For any other label passing it, the conditional
measures have exact dimension $\delta_i$, also in the senses of both
Hausdorff dimensions of a measure. If the label is increasing, its
own one-step entropy is $h_i$. Each level may be chosen independently.

The comparison has three useful intermediate results.

* [Countable cuts](LedrappierYoung/CountableDimension.lean) in both
  directions preserve exact conditional dimension. The proof compares
  two fixed measures using [disjoint balls](LedrappierYoung/UniversalRefinement.lean)
  and a factor of two in radius. It needs no doubling assumption.
* [LeafPartition](LedrappierYoung/LeafPartition.lean) gives a weaker
  dynamical test with a pointwise cutoff and local containment.
  The contraction constant can depend on the pair. Positive overlap
  in both directions identifies the [one-step entropies](LedrappierYoung/OverlapEntropy.lean)
  of increasing labels even without generation.
* [Plaque coordinates](LedrappierYoung/PlaqueCoordinates.lean) carry
  the same exact dimension after restriction to any measurable subset
  of the disk with positive conditional mass and normalization.

### The last positive level in the presence of a zero exponent

The positive-entropy case with all three signs requires two estimates.

1. Choose a cutoff $0<\tau<\chi_q$. For points on the same fast leaf
   with a common observed past, the sequence
   $e^{\tau n}d(f^{-n}x,f^{-n}y)$ tends to zero. Its boundedness and
   the [finite window comparison](LedrappierYoung/VariableWindow.lean)
   give a [uniform contraction estimate](LedrappierYoung/WeightedTube.lean)
   on a block of positive measure. [Contracting slices](LedrappierYoung/NeutralFlag.lean)
   let the positive levels use this estimate without requiring the
   entire observed past to contract.
2. Keep the last fast partition fixed. For each coding slope $p>0$,
   choose an [auxiliary grid](LedrappierYoung/NeutralSpectral.lean) for a
   band of width $\varepsilon$ around zero with $3\varepsilon<p$ and
   $2\varepsilon$ below the fast error rate. The extra coding cost per
   iterate is at most $p\dim E^0$. Sending $p$ to zero proves
   [equality with KS entropy](LedrappierYoung/NeutralGrid.lean).

[RegularSplitting.mixed_disks](LedrappierYoung/MixedDisks.lean)
combines the two arguments and retains the local disk conclusion.

### A global partition and the integrated entropy formula

[PesinFormula](LedrappierYoung/PesinFormula.lean) constructs a measurable
invariant dimension $m(x)$ and one measurable, increasing, generating
unstable partition. On almost every component with a positive exponent,
the entire atom of a typical centre lies in its unstable leaf, even
when points in the atom fail the regularity tests. The neighbourhood
condition for this global partition is relative to a componentwise
conull set. The partition's
one-step conditional entropy is $h_\mu(f)$.
For **any** [unstable partition](LedrappierYoung/GlobalPartition.lean)
$Q$ in the stated sense, including non-increasing ones, it gives

$$
h_\mu(f)\le\int p(x)\,d\mu(x),\qquad
h_\mu(f)=\int p(x)\,d\mu(x)
\quad\Longleftrightarrow\quad
\mu_y^Q\ll\mathcal H^{m(y)}\quad\text{for almost every }y.
$$

Here $p$ is measurable, invariant and integrable. On almost every
ergodic component $\mu_x$, the number $p(x)$ is the sum of positive
exponents with full multiplicities at $\mu_x$-almost every point.
[Two-sided tangent rates](LedrappierYoung/PointwiseSpectrum.lean)
determine this number uniquely. The [unstable dimension](LedrappierYoung/GlobalPartition.lean)
is also unique up to almost sure equality. The conditional law on the right
is taken **under the original measure** $\mu$.

[ObservableSum](LedrappierYoung/ObservableSum.lean) also gives an orbit
formula for the integrand. The logarithmic growth rate exists almost
everywhere for the original probability. With a measurable pointwise
Lyapunov sum already in hand, use `PesinFormula.test_pointwise`. It
proves integrability as well as the bound and the equality test.

The global partition test requires backward asymptotic conditional
fibres. On almost every component having positive exponents it also
requires [leaf subordination](LedrappierYoung/LeafPartition.lean)
at that component's least positive rate. Components without positive
exponents have $m=0$ and impose no absolute continuity restriction.

* The [volume envelope](LedrappierYoung/VolumeEnvelope.lean) of a matrix
  $A$ is the supremum of $|\det(BA+C)|$ over $\|B\|,\|C\|\le 2$.
  At threshold $s$ apply it to $e^{-ns}D f^n$ in bounded frames.
  A [column bound](LedrappierYoung/ShiftedUpper.lean) and
  [compression to the expanding band](LedrappierYoung/ShiftedLower.lean)
  identify the limiting log growth with
  $P(s)=\sum_{\chi_j>s}(\chi_j-s)\dim E_j$.
  Thus $p=P(0)$, and the right slope at zero is $-m$.
* The [first reciprocal scale](LedrappierYoung/ProfileCut.lean) with
  the exact initial slope gives a measurable choice of rate. The
  [global construction](LedrappierYoung/GlobalConstruction.lean) uses
  that index to choose among [increasing grids](LedrappierYoung/IncreasingGrid.lean)
  of exponential resolution. This works for different spectra and
  unstable ranks on different components.
* [Backward Birkhoff averages](LedrappierYoung/AsymptoticComponent.lean)
  identify the component along typical fibres. The
  [conditional laws agree](LedrappierYoung/ComponentLaw.lean) there.
  A [Borel test for absolute continuity](LedrappierYoung/HausdorffAC.lean)
  permits transfer from components despite the potential failure of
  σ-finiteness for ambient Hausdorff measure. Integrating the same
  [one-step information](LedrappierYoung/GlobalEntropy.lean) also
  identifies the entropy of any increasing unstable partition.

### Invariant probabilities and PaperLib

For an invariant probability $\mu$ let $\mu_x$ be the ergodic component
at $x$. There is an invariant integrable function $H$ such that

$$
h_\mu(f)=\int H(x)\,d\mu(x),\qquad
H(x)=h_{\mu_x}(f)=
\sum_{i=1}^{q(x)}\chi_i(x)(\delta_i(x)-\delta_{i-1}(x))
\quad\text{for almost every }x.
$$

The inverse sum on the same component has the same value. A
[uniform bound](LedrappierYoung/EntropyBound.lean) on component entropy
gives a finite real integral. The flags and dimensions are chosen within
each component. The theorem proves integrability of their weighted sum
and makes no joint measurability assertion for the individual choices.

The [pinned sources](Vendor/README.md) from Google DeepMind's PaperLib
supply the ergodic component kernel, invariance, disintegration of the
measure and almost sure ergodicity. The proof of
[KS entropy disintegration](LedrappierYoung/EntropyDecomposition.lean)
works on any standard Borel probability space, even at infinite entropy.
It uses the [component factor](LedrappierYoung/InvariantFactor.lean)
with identity dynamics, dominated convergence for
[finite partition rates](LedrappierYoung/ComponentRates.lean) and
monotone convergence along a [common generating sequence](LedrappierYoung/GeneratingSequence.lean).

## Compact surfaces, including zero exponents

For a C² diffeomorphism of a compact Riemannian surface without boundary,
[ledrappier_young_surface_C2](LedrappierYoung/SurfaceFormula.lean) proves
the entropy and conditional dimension formula for **every ergodic invariant
probability**. No hypothesis on the spectrum or entropy is needed.
For a C¹ diffeomorphism with locally Hölder derivative, use
[ledrappier_young_surface](LedrappierYoung/SurfaceFormula.lean).

```lean
import LedrappierYoung

#check LedrappierYoung.ledrappier_young_surface_C2
#check LedrappierYoung.ledrappier_young_surface
#check LedrappierYoung.surface_conditional_dimensions
```

The conclusion [TwoSidedFormula](LedrappierYoung/NeutralFormula.lean)
contains the tangent spectrum and the full [UnstableFlag](LedrappierYoung/RiemannianFormula.lean)
for the map and its inverse, together with equality of their KS entropies.
Zero rates are retained in the splitting. The positive rates index the
flag in each direction. Its disks are bi-Lipschitz and the assertions
about atoms on disks are relative to a common set of full measure.

For positive entropy on a surface the proof derives two exponents
$u>0>s$. The [conditional dimensions](LedrappierYoung/SurfaceFormula.lean)
are strictly positive and satisfy

$$
h_\mu(f)=u\,\delta^u=(-s)\,\delta^s.
$$

Every partition satisfying the corresponding local fast partition
test gives the same exact dimension. At zero entropy every such
conditional probability is almost surely a point mass.

### Earlier special cases

- [ledrappier_young_zero_entropy](LedrappierYoung/NeutralFormula.lean)
  allows any combination of positive, zero and negative exponents.
- [ledrappier_young_no_mixed_center](LedrappierYoung/NeutralFormula.lean)
  gives both directions when positive, zero and negative rates do not
  all occur together. In particular, it covers any spectrum with at
  most two distinct rates, regardless of multiplicities.
- [ledrappier_young_low_dimension](LedrappierYoung/SurfaceFormula.lean)
  removes all spectral restrictions in dimensions zero, one and two.

Two arguments explain why the surface result follows.

1. **Positive entropy forces both signs.** For nonpositive exponents,
   [finite-time tracking](LedrappierYoung/Subexponential.lean) gives,
   for every $\varepsilon>0$ and almost every $x$, for all large $n$,

   $$
   d(x,y)<e^{-n\varepsilon}\quad\Longrightarrow\quad
   \max_{0\le j\le n}d(f^j x,f^j y)\le e^{-n\varepsilon/2}.
   $$

   A [small-ball mass bound](LedrappierYoung/TypicalMass.lean) and
   [Shannon–McMillan–Breiman](LedrappierYoung/SlowEntropy.lean)
   bound the entropy by $D\varepsilon$ with $D$ independent of
   $\varepsilon$. This gives [zero entropy](LedrappierYoung/Nonpositive.lean).
   Apply the same argument to the inverse. In dimension two the two
   [strict signs](LedrappierYoung/PositiveSpectrum.lean) exhaust the
   tangent space.
2. **Zero entropy determines the present from the remote past.**
   A finite observation is predictable from its full past. For a
   countable family of fine observations with slowly shrinking boundary
   widths, exponentially backward asymptotic points have identical
   remote names. [Prediction](LedrappierYoung/ZeroPast.lean) propagates
   agreement to time zero. Thus on one invariant conull set every
   positive-rate backward leaf meets the set in at most one point.
   This implies the [Dirac law](LedrappierYoung/ZeroLaw.lean) even
   without ergodicity or smoothness. On a manifold, the
   [singleton flag](LedrappierYoung/ZeroFlag.lean) still has
   [local disks](LedrappierYoung/ZeroDisk.lean) of the ranks prescribed
   by the positive tangent spaces.

## Hyperbolic measures on compact Riemannian manifolds

[ledrappier_young](LedrappierYoung/BothDirections.lean) proves the entropy
formula for an ergodic invariant probability on a compact Riemannian
manifold without boundary, under the following hypotheses.

- The map is a C¹ diffeomorphism. In fixed source and target charts its
  derivative is locally Hölder of some positive exponent. This is
  [ChartHolder](LedrappierYoung/PairDerivative.lean). The constants and
  neighbourhoods can vary. The proof derives the same exponent for the
  [inverse](LedrappierYoung/InverseHolder.lean).
- Almost everywhere, no nonzero tangent vector has forward logarithmic
  growth rate zero. This is [NoZeroRate](LedrappierYoung/RiemannianFormula.lean).
  Existence of the rates and the splitting is proved.

The distance is the Riemannian distance in mathlib's
`IsRiemannianManifold` sense. For a C² diffeomorphism on a C² manifold
use [ledrappier_young_C2](LedrappierYoung/BothDirections.lean) with just
ergodicity and the exclusion of zero rates.

The conclusion [RiemannianFormula](LedrappierYoung/RiemannianFormula.lean)
gives a tangent splitting, ordered exponents and a nested family of
increasing measurable partitions. Write $\chi_1>\cdots>\chi_q>0$ for the
distinct positive exponents, $E_i(x)$ for the corresponding tangent
spaces and $\delta_i$ for the exact dimensions of the conditional laws.
With $h_0=\delta_0=0$ it proves

$$
h_i-h_{i-1}=\chi_i(\delta_i-\delta_{i-1}),\qquad
0\le\delta_i-\delta_{i-1}\le\dim E_i(x),\qquad
h_\mu(f)=\sum_{i=1}^{q}\chi_i(\delta_i-\delta_{i-1}).
$$

The [disk description](#local-disk-formula) and
[partition comparison](#changing-the-partition) below apply to this
same flag. The statement includes the Ruelle bound and its equality
criterion in terms of the final conditional dimension. The disks are
bi-Lipschitz. For C¹ representatives of the atoms see the
[differentiable plaque theorem](#differentiable-plaques).

### Two time directions

[ledrappier_young_both](LedrappierYoung/BothDirections.lean) applies
the result to both time directions and proves that the entropies are
equal. The [inversion argument](LedrappierYoung/InverseEntropy.lean)
already gives equality of the name entropies for every finite partition
and every length. If the forward spectrum consists of just two rates
$u>0>s$ of any multiplicities, [ledrappier_young_saddle](LedrappierYoung/SaddleFormula.lean)
gives

$$
h_\mu(f)=u\,\delta^u=(-s)\,\delta^s.
$$

These dimensions concern the two conditional laws. No assertion about
the ambient dimension of $\mu$ is needed.

### From the derivative to local dynamics

1. [Riemannian chart bounds](LedrappierYoung/RiemannianChart.lean)
   hold for every pair of points in a neighbourhood. A
   [finite choice of patches](LedrappierYoung/MetricPatches.lean)
   uses the same index for the chart and the tangent trivialization.
2. [Borel extensions](LedrappierYoung/BorelAtlas.lean) and the
   [compact-pair estimate](LedrappierYoung/PairDerivative.lean) give
   [one scale](LedrappierYoung/ManifoldAtlas.lean) valid for every
   centre, including points where the selected index changes.
3. The [coordinate derivative](LedrappierYoung/ChartMatrix.lean)
   is the actual tangent map in the selected frame. The
   [tangent rate test](LedrappierYoung/TangentRates.lean) characterizes
   each nonzero vector of an exponent space by both its forward and its
   backward growth. It also identifies the ranks of all partial sums.
4. [HyperbolicMeasure](LedrappierYoung/HyperbolicMeasure.lean) separates
   two cases. A positive exponent allows the local disk construction
   below. If every exponent is negative, almost every centre has a
   [forward contracting ball](LedrappierYoung/FullContraction.lean).
   [Recurrence on pairs](LedrappierYoung/StableEntropy.lean) then forces
   almost every centre to be an atom. The entropy is zero and the
   [empty flag](LedrappierYoung/EmptyFlag.lean) realizes the empty sum.

## Local disk formula

The ambient chart version is
[RegularSplitting.subordinate_entropy_dimension](LedrappierYoung/SubordinateFormula.lean).
The theorem without the namespace prefix also constructs the splitting.
[DiskFormula](LedrappierYoung/DiskFormula.lean) gives a single invariant
conull set $W$, one countable observation and a nested flag of labels
$\xi_i$. It includes the entropy identities and bounds below.

For each positive exponent $\chi_i$ and for any fixed rate $v$ in a
nonempty interval immediately below $\chi_i$, almost every $x$ admits
a radius $r>0$ and a bi-Lipschitz disk $j$ centred at $x$ such that

$$
\xi_i(x)\cap B(x,r)=W\cap j(\overline B(0,1))\cap B(x,r).
$$

The parameter space has dimension $\dim\bigoplus_{k\le i} E_k(x)$.
Every point in the disk satisfies
$d(T^{-n}x,T^{-n}j(s))\le C e^{-vn}$ for $n\ge0$. The
[local equality](LedrappierYoung/AtomDisk.lean) uses the ordinary metric
on $X$. It holds relative to $W$, which need not have full leaf volume.
This ambient result is metric. On a manifold the
[differentiable plaque theorem](#differentiable-plaques) supplies C¹ representatives.

### Why the observation has leafwise interior

1. On a [compact block](LedrappierYoung/SpectralWindows.lean) of positive
   measure we prove a finite test. If two orbits shadow the same reference
   for $2l$ backward steps within a prescribed shrinking tube, their
   distance at the [midpoint](LedrappierYoung/ChartMidpoint.lean) satisfies
   $d_l\le e^{-al}\max(d_0,d_{2l})$ for all sufficiently large $l$.
   Only the reference needs to be regular.
2. [Mark visits](LedrappierYoung/MarkerTube.lean) to a smaller tube about
   the block. Compact projection gives measurable sublevels of the
   truncated weighted distance. A typical threshold keeps the entire
   past of the marker stable under sufficiently small faster perturbations.
3. For each orbit, [measure the gaps](LedrappierYoung/MarkerCost.lean)
   by the supremum of the integers $n$ such that some past interval
   $[j,2j+n)$ has no marker. This dominates the initial waiting time,
   is finite almost surely and changes by at most one per iterate.
   The [translated grid](LedrappierYoung/MarkerGrid.lean) refines
   exponentially in this cost, with bounded branching.
4. Near a long gap, the extra resolution pays for a longer
   [comparison window](LedrappierYoung/MarkerDecay.lean). A
   [maximum principle](LedrappierYoung/VariableWindow.lean) yields
   exponential decay of past fibres even for unbounded gaps.
   [TubeWindows.observation](LedrappierYoung/TubeObservation.lean)
   supplies both contraction and clearance for the same past.
5. The [disk construction](LedrappierYoung/InclusiveDisk.lean) includes
   the selected space in the fast sum and uses an empty middle block.
   This works at the final level as well. Clearance puts nearby regular
   disk points in the atom. The uniform estimate over the atom at a
   typical centre and uniqueness of the fast graph give the reverse
   inclusion.

There is a [finite alphabet variant](LedrappierYoung/SubordinateFormula.lean)
when evaluation of the backward derivative is continuous and no nonzero
two-sided solution of the linear recurrence stays bounded. A
[hyperbolic splitting](LedrappierYoung/HyperbolicPair.lean) with uniform
bounds for one iterate suffices for the latter condition. A
[compactness argument](LedrappierYoung/LinearWindow.lean) and
[normalization of chords](LedrappierYoung/AmbientWindow.lean) yield
uniform contraction of all sufficiently close backward orbit pairs.
The [finite observation](LedrappierYoung/FiniteObservation.lean) then
has clearance at every positive rate.

### Changing the partition

[RegularSplitting.intrinsic_dimensions](LedrappierYoung/IntrinsicDimension.lean)
proves that the same $\delta_i$ works for every measurable label passing
the [fast partition test](LedrappierYoung/FastPartitionTest.lean) at $\chi_i$.
The test requires a conull set and some $0<b<\chi_i$ such that

- the atom is contained in the fast set at $b$ and contains a relative
  neighbourhood for the weighted distance
  $\sup_n e^{bn}d(T^{-n}x,T^{-n}y)$ on that fast set,
- for each $b<a<\chi_i$, nearby regular points in the atom satisfy a
  common bound $C(x,a)e^{-an}$ on their backward distance to the centre.

The constructed labels pass this test. Any two such labels
[agree locally](LedrappierYoung/LocalAgreement.lean) on the intersection
of their regular sets. Conditioning on their joint label shows that the
two [conditional measures](LedrappierYoung/LocalLaw.lean) are proportional
on a ball around almost every centre. This transfers exact dimensionality
without a measurability assumption on the choice of ball or disk. The
partial entropy increments refer to the constructed increasing flag.
The other labels need not be increasing.

## Hyperbolic entropy formula from ambient charts

The setting is a homeomorphism of a compact metric space preserving an
ergodic Borel probability measure. The inputs are the
[ambient chart hypotheses](#from-an-ambient-derivative-to-fast-disks)
and the bounded invertible matrix cocycle of the forward derivative.
The coordinate family may vary measurably with the centre.

[ambient_entropy](LedrappierYoung/AmbientEntropy.lean) constructs a
regular Oseledets splitting. Suppose at least one exponent is positive
and none is zero. For any such regular splitting,
[RegularSplitting.entropy_dimension](LedrappierYoung/AmbientFormula.lean)
constructs a countable observation $w$ and a flag of measurable labels.
Number the positive exponents $\chi_1>\cdots>\chi_q>0$. The formal
statement indexes the spectrum from zero and the positive flag levels
from one.

On a common conull set the level $i$ atom through $x$ consists exactly
of the points $y$ satisfying both conditions

$$
w(T^{-n}y)=w(T^{-n}x)\quad(n\ge0),\qquad
\limsup_{n\to\infty}\frac1n\log d(T^{-n}x,T^{-n}y)<-\tau_i .
$$

The cutoff $\tau_i$ lies below $\chi_i$ and above every slower exponent.
The last cutoff is negative. The common past itself then defines the
last label on the regular core.

The [conditional laws](InvariantGraphs/Partitions.lean) of these labels
are [exact dimensional](ConditionalDimension.lean) almost everywhere,
with dimensions $\delta_i$. For $\delta_0=0$ and multiplicities
$m_i=\dim E_i(x)$, the theorem gives

$$
h_i-h_{i-1}=\chi_i(\delta_i-\delta_{i-1}),\qquad
0\le\delta_i-\delta_{i-1}\le m_i,\qquad
h_\mu(T)=\sum_{i=1}^q\chi_i(\delta_i-\delta_{i-1}).
$$

It also proves $h_\mu(T)\le\sum_i\chi_i m_i$ with equality exactly when
$\delta_q$ is the dimension of the sum of all positive spaces.
For smooth manifolds, [the volume argument](#entropy-equality-and-leaf-volume)
adds the equivalent absolute continuity criterion.

### The earlier construction without disk interiors

The original entropy-only theorem uses a different observation.
The argument after the first step applies to both constructions.

1. The [terminal estimate](LedrappierYoung/SpectralTerminal.lean) uses
   the negative slow gap at one fixed precision. It bounds the backward
   distance to a regular centre $z$ by $C(z)e^{-sn}$, with $s>0$, for
   every point tracking $z$. A [dyadic grid](LedrappierYoung/RadiusGrid.lean)
   below that radius gives a countable observation with uniformly bounded
   branching. The [embedding](LedrappierYoung/AmbientEmbedding.lean) and
   [Lipschitz estimates](LedrappierYoung/AmbientLipschitz.lean) needed for
   the grid follow from the charts.
2. For each new precision choose a [measurable representative](LedrappierYoung/PastRepresentative.lean)
   $z$ in almost every past fibre, regular for both chart systems.
   The new radius satisfies $\rho(T^{-n}z)\ge \rho(z)e^{-\zeta n}$
   with $\zeta<s$. The whole fibre fits into this new tube from time

   $$
   N(z)=\max\left(0,\left\lceil
   \frac{\log C(z)-\log\rho(z)}{s-\zeta}\right\rceil\right)
   $$

   onwards. The [delay](LedrappierYoung/TrackingDelay.lean) is constant
   on the fibre. Its mean can be infinite.
3. [Pull the transverse coordinate back](LedrappierYoung/DelayedControl.lean)
   from that common time. The first $N(z)$ steps change only the
   [measurable prefactor](LedrappierYoung/ControlShift.lean).
   [Rational inner margins](LedrappierYoung/CommonBand.lean) give a common
   conull set for all real tolerances. The
   [flag argument](LedrappierYoung/DelayedFlag.lean) uses the same
   observation throughout. The radii themselves need no common lower bound.

## From an ambient derivative to fast disks

[spectral_local_estimates](LedrappierYoung/AmbientDisks.lean) starts with
an invertible, measurable matrix cocycle $A$ over an ergodic probability
system. Both $A$ and $A^{-1}$ have a common uniform norm bound. The
geometric inputs are given before splitting into exponent spaces.

- [AmbientCharts](LedrappierYoung/AmbientCharts.lean) gives measurable
  charts and backward transitions. The charts are uniformly bi-Lipschitz
  with constant $B$, their domains contain balls of a common radius
  $u>0$, and their images contain the Euclidean ball of radius three.
- [AmbientDerivative](LedrappierYoung/AmbientDerivative.lean) requires
  differentiability on that coordinate ball, derivative $A(T^{-1}x)^{-1}$
  at the origin, and a uniform bound $M\|v\|^\alpha$ for the change of the
  derivative from the origin to $v$, with $\alpha>0$.

The theorem constructs one regular splitting with decreasing exponents
$\lambda_i$. Choose $\lambda_i>0$ and $\tau<a<\lambda_i<a'<t$ with
all faster exponents above $t$ and all slower exponents below $\tau$.
Either outer band may be empty. For every $\zeta>0$ the
[conclusion](LedrappierYoung/SpectralDisks.lean) gives an invariant
conull set and a positive measurable tracking radius satisfying
$|\log\rho(Tx)-\log\rho(x)|\le\zeta$.

At each regular centre $x$ there is a bi-Lipschitz disk over the unit
ball in the faster directions. Its backward distance to the centre is
at most $3B e^{-tn}$ at time $n$. If $T^{-1}$ is continuous, a smaller
disk [tracks the centre](LedrappierYoung/DiskTracking.lean) for every
past time and lies in every fast set with cutoff below $t$.

For a measurable choice of reference $z(x)$ the metric test is

$$
d(T^{-n}z(x),T^{-n}x)\le \rho(T^{-n}z(x)) \quad(n\ge0).
$$

On measurable sets satisfying this test the theorem constructs
measurable transverse coordinates in the selected exponent space.
[BackwardControl](LedrappierYoung/BackwardControl.lean) holds for
comparison pairs with the same reference on the same $\tau$-fast set.

### Moving spaces and nonlinear error

[regular_splitting](LedrappierYoung/RegularSplitting.lean) needs only
logarithmic integrability in both directions. The same invariant conull
set works for every subset of the spectrum and every angle tolerance.
The proof chooses [measurable orthonormal bases](LedrappierYoung/MeasurableBasis.lean)
of fixed rank. The [coordinate cocycle](LedrappierYoung/BandCocycle.lean)
preserves the ambient norm of each transported vector at every integer
time. [Band rates](LedrappierYoung/BandRates.lean) allow the two time
directions to select different exponents of a sum.

The [assembly map](LedrappierYoung/SpectralCoordinates.lean) $L_x$ adds
the three vectors, so $\|L_x\|\le3$ for the product maximum norm. Its
measurable inverse $G_x$ satisfies
$\|G_{T^{-n}x}\|\le C_\theta(x)e^{\theta n}$ for every $\theta>0$
by [angle control](LedrappierYoung/AngleControl.lean). Uniform separation
between the spaces is unnecessary.

With a one-step bound $K\ge1$ in both directions, the
[logarithmic change](LedrappierYoung/DiagonalCost.lean) of
$H(x)=\max(1,\|G_x\|)$ is at most $2\log K$. In the new coordinates
the Hölder coefficient is bounded by $3^{1+\alpha} M H(T^{-1}x)$.
The [normalization](LedrappierYoung/NormalBlocks.lean) multiplies the
frame cost by $H$ before choosing $r$, giving $H(x)r(x)\le1$.
Consequently the [metric radius](LedrappierYoung/MetricTracking.lean)
$\rho(x)=\min(u,1)r(x)^3/(4B)$ suffices for the coordinate test below.
The final conull set and radius can depend on the chosen rates and accuracy.

## Lyapunov norms and nonuniform chart radii

The two main results here have different starting points. The first
works on the varying subspaces of a matrix cocycle. The second starts
in local coordinates in which the three bundles are already identified
with fixed finite-dimensional real inner product spaces.

### A norm on each Oseledets space

[oseledets_backward_norm](LedrappierYoung/LyapunovGrowthShift.lean)
applies the two-sided multiplicative ergodic theorem to an invertible
matrix cocycle over an ergodic probability system, with the logarithmic
integrability assumptions on the cocycle and its inverse. Write $P_x(k)$
for transport by $k$ steps **backward**. On the space of forward exponent
$\lambda_i$, put $c=-\lambda_i$ and set

$$
N_x(v)^2=\sum_{k\in\mathbb Z} e^{-2ck-2\delta |k|}
               \|P_x(k)v\|^2 .
$$

On one conull set, for every $\delta>0$, the sum converges,
$N_x(v)\ge\|v\|$, and

$$
e^{c-\delta}N_x(v)\le N_{T^{-1}x}(P_x(1)v)
          \le e^{c+\delta}N_x(v).
$$

The [Gram series](LedrappierYoung/GramFrame.lean) realizes this norm by
a linear isomorphism on the subspace. The statement about this exact
isomorphism is pointwise.

### From growth rates to local fast disks

[RawCharts.local_estimates](LedrappierYoung/LocalLyapunov.lean) starts with
an invariant conull set, measure preservation in both directions and the
following local data.

- [RawCharts](LedrappierYoung/ReferenceCharts.lean) provides measurable
  local coordinates covering the unit ball, the backward coordinate
  transitions and the inverse middle and slow blocks. The inverse charts
  have a uniform Lipschitz bound. The forward chart distortion along past
  orbits admits an arbitrarily small exponential loss.
- [RawDerivative](LedrappierYoung/NormalizedChart.lean) gives a block
  diagonal derivative at zero and Hölder control with a common constant
  on the original unit balls.
- [BlockGrowth](LedrappierYoung/BlockGrowth.lean) gives two-sided vector
  growth on the three blocks and uniform bounds on the original
  one-step operators and inverses. Both outer blocks may contain several
  exponents. The middle block has a single exponent.

For each choice of strict rate margins the theorem constructs an
invariant conull set $Y$ and measurable radii $0<r(x)\le1$. Each $x\in Y$
has a bi-Lipschitz disk $j_x$ over the fast unit ball with $j_x(0)=x$.
For the chosen fast rate $t$ and all $n\ge0$ it satisfies

$$
d(T^{-n}x,T^{-n}j_x(s))\le B e^{-tn},\qquad
d(s,u)\le C(x)d(j_x(s),j_x(u)),\qquad
d(j_x(s),j_x(u))\le B d(s,u).
$$

[Atlas.disk](LedrappierYoung/FastDisks.lean) identifies its image with
the points remaining in the prescribed tube. The graph in coordinates
is measurable. The disk parametrization in the original space is
asserted separately at each centre.

### How the construction controls the constants

1. [BlockGrowth.frames](LedrappierYoung/LyapunovFrame.lean) spends
   half of the available exponent tolerance on the norm. A small dilation
   and [countable approximation](LedrappierYoung/FrameSelection.lean)
   select measurable frames with nonexpanding inverses.
2. The [logarithmic jumps](LedrappierYoung/FrameCost.lean) of the frame
   costs control a [common radius](LedrappierYoung/RegularScale.lean).
   The underlying [tempering argument](LedrappierYoung/TemperedRadius.lean)
   uses integrability of the one-step log increment and recurrence.
   The log cost itself can have infinite integral.
3. [Rescaling by $4/r(x)$](LedrappierYoung/ScaledFrame.lean) gives
   [derivative control](LedrappierYoung/ScaledDerivative.lean) on a fixed
   ball of radius four. If the log radius changes by at most $\zeta$ per
   step, the normalized frame at time $-n$ has norm at most
   $4r(x)^{-2} e^{2\zeta n}$.
4. [RawCharts.construct](LedrappierYoung/ChartConstruction.lean) also
   allows centres to use a common reference orbit. The test `Follows`
   requires the original coordinate of the centre in the reference chart
   at each past time to have norm at most $r(T^{-n}z)^2/4$ and to be
   defined there. This keeps the normalized centre inside the unit ball.
   For comparison pairs with the same reference, the construction gives
   coverage, overlap and the three transverse estimates below, with the
   last estimates restricted to pairs on the same coarse leaf.

## Fast graphs from local derivative estimates

[PesinCharts.adaptive_formula](LedrappierYoung/PesinCharts.lean) proves the
flag formula with a countable observation adapted to the tracking radii.
`PesinCharts.finite_formula` gives a finite observation under a uniform
lower bound on the radii. Both start with a **given family of moving
charts**. They construct the transverse coordinates used below and prove
the terminal leaf condition in the presence of a negative final gap.

[PesinCharts.entropy_dimension](LedrappierYoung/ChartFormula.lean)
states the finite case directly. For the constructed flag, with exact
conditional dimensions $\delta_i$, positive exponents $\chi_i$ and middle
block dimensions $m_i$, it gives

$$
h_\mu(T)=\sum_{i=1}^q\chi_i(\delta_i-\delta_{i-1})
\le \sum_{i=1}^q\chi_i m_i,\qquad
0\le\delta_i-\delta_{i-1}\le m_i.
$$

Equality in the entropy bound holds precisely when
$\delta_q=\sum_{i=1}^q m_i$. The proof sums the nonnegative
dimension deficits with positive weights. It also applies to countable
observations via `Realized.entropy_dimension`. Full dimension alone
does not establish absolute continuity.

### What the charts must provide

On each regular patch $U\cap\overline B(z,\rho(z))$, write the backward
map in coordinates $S\times W\times V$ for the faster directions, the
current exponent $\chi_i$ and the slower directions. Use the maximum
of the three norms. In [DerivativeBlocks](LedrappierYoung/ChartDerivative.lean)
the derivative on each convex working set is within $\varepsilon$ of
a block diagonal operator $L\oplus D\oplus H$ with

$$
\|L\|\le e^{-\ell},\qquad
e^{-(\chi_i+\delta)}\|w\|\le\|Dw\|\le e^{-(\chi_i-\delta)}\|w\|,\qquad
\|Hv\|\ge e^{-\nu}\|v\|.
$$

Here $D,H$ are invertible, $\ell>f>\tau_{i-1}$ and $\nu<\tau_i$.
The blocks may vary with the orbit and time. [SplitStep.of_holder](LedrappierYoung/SplitDerivative.lean)
gives a local test when the derivative at the centre is block diagonal.
A Hölder bound with constant $M>0$ and exponent $\alpha>0$ gives the
required error on the ball of radius $(\varepsilon/M)^{1/\alpha}$.

[Atlas](LedrappierYoung/MovingChart.lean) specifies measurability, the
change of coordinates along backward orbits, distortion with loss
$e^{\eta n}$, coverage of the shrinking tubes and overlap for comparison
pairs. Such pairs use the same time-zero chart. At interior levels only
tracked pairs on the same coarse leaf need this compatibility. At the last
level all tracked pairs need it. [DerivativePatch](LedrappierYoung/DerivativePatch.lean)
requires charts for each positive $\eta,\delta,\varepsilon$ and each
$f+\eta\le g<\ell$. The charts may change with the tolerances, while
the regular patch and the tracking radii stay fixed.

### How the geometry is obtained

1. Prescribe the initial fast displacement. Write the displacement at
   time $-n$ as $e^{-gn}u_n$ with $\|u_n\|\le1$. The
   [update](LedrappierYoung/WeightedUpdate.lean) solves the fast component
   at $n+1$ and the complementary component at $n$ using $(D\oplus H)^{-1}$.
   The [choice of margins](LedrappierYoung/RateMargins.lean) makes the
   contraction factor $\max(e^{g-r},\kappa+R e^{-g})$ strictly less than one.
2. [Measurable Picard iteration](LedrappierYoung/SequencePicard.lean) and
   [lifting back to the system](LedrappierYoung/ChartOrbits.lean) give a
   [Lipschitz graph](LedrappierYoung/FastGraph.lean) over the fast unit ball.
   Each graph meets the section with zero fast coordinate exactly once
   inside the tube. The middle coordinate there is measurable in the centre.
3. The [three cone estimates](LedrappierYoung/ThreeCones.lean) control
   both the original chord and the [section chord](LedrappierYoung/ProjectedChords.lean).
   On the section the initial fast difference vanishes and the slow
   component cannot dominate a nonzero chord. [Changing the norm](LedrappierYoung/NormedCoordinate.lean)
   on $W$ preserves the rates and gives a coordinate in the cube of
   dimension $\dim W$.
4. If the last slow bound has $\nu<0$, compactness puts every pair in
   the fast relation at any negative test cutoff. Choosing one between
   $\nu$ and zero, the same cone argument puts tracked pairs in the
   last leaf even when $\tau_q>0$.

As a check on the graph construction, [parabolic_graph](LedrappierYoung/ParabolicGraph.lean)
proves for $F(s,v)=(s/4,v/2+s^2/16)$ that

$$
\bigl(\forall n\ge0,\ \|F^n(s,v)\|_\infty\le 3^{-n}\bigr)
\quad\Longleftrightarrow\quad
|s|\le1\ \text{ and }\ v=-s^2/7.
$$

## Transverse regularity from backward distances

[LocalSections.adaptive_formula](LedrappierYoung/LocalSections.lean)
constructs the observation and the flag from local estimates. It proves the
[entropy identities and rank bounds](FiniteFlag.lean) below as well as
relative subordination. Its hypotheses include no spatial Hölder exponent
or expansion law for a transition between transverse coordinates.
`LocalSections.finite_formula` covers radii bounded away from zero.

### Local estimates

Use the compact ergodic system, invariant conull set $U$, backward tracking
radii and mesh assumptions described below. Choose interlacing cutoffs
$\max(0,\tau_i)<\chi_i<\tau_{i-1}$ for $1\le i\le q$, with $e^{\tau_0}$
bounding the forward Lipschitz constant. At step $i$, fix a fast error
rate $f>\tau_{i-1}$. For every $0<a<\chi_i<b<\tau_{i-1}$ and each
regular centre $z$, use a bounded measurable coordinate $\pi$ in
$[-1,1]^{m_i}$ and a finite measurable prefactor $C(x)\ge1$.
The choices can depend on $a,b,z$.

Compare regular points $x,y$ in the closed ball of radius $\rho(z)$
about $z$ when $y\in W_{\tau_i}(x)$ and the backward orbits track within
$\rho(T^{-n}x)$ for all $n$. Put $d_n=d(T^{-n}x,T^{-n}y)$ and
$D=\|\pi(x)-\pi(y)\|_\infty$. The [three inequalities](LedrappierYoung/BackwardControl.lean)
required for every $n\ge0$ are

$$
\begin{aligned}
d_n&\le C(x)(e^{-an}d_0+e^{-fn}),\\
d_n&\le C(x)(e^{-an}D+e^{-fn}),\\
D&\le C(x)e^{bn}(d_n+e^{-fn}).
\end{aligned}
$$

[RateBand.of_cones](LedrappierYoung/Bands.lean) gives a sufficient
one-step criterion. Slide the endpoints to a common section along fast
leaves. Use [moving charts](LedrappierYoung/SectionBounds.lean) on the
original chord, the two displacements and the section chord. A
[slow cone estimate](LedrappierYoung/SectionCone.lean) on the last chord
gives the lower bound. The derivative criterion above constructs the representatives
and proves the estimates directly.

### How the backward estimates are used

* One representative centre for each occupied symbol suffices to
  [assemble the charts](LedrappierYoung/LocalSections.lean). The
  choices on overlaps need no transition rules. Within a common coarse
  past the estimates [identify the fine classes](LedrappierYoung/FastDistinction.lean)
  by $D=0$ and give the contraction blocks for the measurable flag.
* For the distance at time $j<n$, compare the two coordinate readings
  through the [same ambient chord](LedrappierYoung/BackwardWindow.lean)
  at time $-k$. At time zero use the upper bound with $k$ backward
  steps. At time $j$ use the lower bound with $j+k$ backward steps.
  For any $r>\chi_i$ one can [choose](LedrappierYoung/Balance.lean)
  $\chi_i<p\le r$, $k=\lfloor tn\rfloor$ and a narrow enough band
  so that $b+(b-a)t<p<(f-b)t$ and $2p-b\le r$.
  This controls the whole coding horizon for matching coarse histories,
  with only the two endpoint pairs required in a large set.
* The same comparison at time zero puts a ball of radius $e^{-rn}$
  inside a padded transverse cell at scale $e^{-pn}$.
  [BackwardCharts.holder](LedrappierYoung/NearLipschitz.lean) also
  yields, for every $0<\alpha<1$, a coordinate that is uniformly
  $\alpha$-Hölder on arbitrarily large measurable sets along coarse
  classes. The coordinate can depend on $\alpha$ and stays fixed as the
  exceptional measure decreases. Lipschitz regularity does not follow
  from this statement.
* [WindowChart.cell_cost](LedrappierYoung/WindowChart.lean) records
  corrections at bad endpoints. This permits the same
  [mass comparison](LedrappierYoung/ChartCompare.lean) even when the
  intermediate iterates leave the good set.

For an observation already chosen, use
[BackwardFlag.formula](LedrappierYoung/BackwardFlag.lean).
[Data.formula_of_mixed](LedrappierYoung/RecurrentFormula.lean)
allows different criteria at different steps. `Tower.partial_of_mixed`
requires no terminal block. The hyperbolic construction supplies a
terminal block for the full formula. Alternatively, use the
[neutral criterion](#a-criterion-for-a-neutral-transverse-direction).

[ShiftExample.backward_binary](LedrappierYoung/BinaryCharts.lean)
verifies the local criterion for every ergodic joining in the two-speed
example below. The [exact backward distances](LedrappierYoung/ShiftDistances.lean)
and a [finite precision estimate](LedrappierYoung/DigitBounds.lean)
supply both transverse coordinates. The proof uses cutoffs $\log 5$,
$\log 3$, and $-1$, with fast error rates $\log 8$ and $\log 4$.

## Flags from recurrent blocks

The original one-step route, [Recurrent.Data.formula](LedrappierYoung/RecurrentFormula.lean),
constructs a nested family of increasing measurable partitions and proves the
[finite flag formula](FiniteFlag.lean). For the partial entropies $h_i$
and almost surely exact conditional dimensions $\delta_i$, it gives

$$
h_i-h_{i-1}=\chi_i(\delta_i-\delta_{i-1}),\quad
0\le\delta_i-\delta_{i-1}\le m_i,\quad
h_\mu(T)=h_q=\sum_{i=1}^q\chi_i(\delta_i-\delta_{i-1}).
$$

The ambient system is an invertible map with continuous inverse on a
compact metric space, with an ergodic invariant probability and
[a family of padded partitions](LedrappierYoung/Mesh.lean). The initial
level consists of points. At each positive level choose a cutoff
$\tau_i<\chi_i$, with $\chi_i>0$ and the cutoffs in nonincreasing order.
Write $W_\tau(x)$ for the points whose backward distance to $x$ has
upper logarithmic rate strictly below $-\tau$.

### What is assumed

* A countable measurable observation $a$ with a uniform bound on the
  number of possible successors of each symbol. Every finite observation
  has this property. Two points have the same past if $a(T^{-n}x)=a(T^{-n}y)$
  for every $n\ge0$.
* On an invariant Borel set $U$ of full measure, take pairs with the
  same past and $y\in W_{\tau_i}(x)$. For each
  $\max(0,\tau_i)<r<\chi_i$ there is a positive-measure block of centres
  where $d(T^{-n}x,T^{-n}y)\le C e^{-rn}$ for all such $y$ and all $n$.
  Both the block and $C$ may depend on the level and rate. The blocks
  need not intersect. See [Blocks](LedrappierYoung/RecurrentCode.lean).
* For adjacent relations, [LeafCoordinates](LedrappierYoung/LeafCoordinates.lean)
  requires a measurable transverse chart constant on fine classes, separating
  these classes inside coarse ones, with the expansion and piecewise
  Hölder estimates described [below](#exact-dimensions-from-transverse-charts).
* On one [terminal block](LedrappierYoung/TerminalBlock.lean) of positive
  measure, agreement of the past implies membership in $W_{\tau_q}(x)$
  for regular pairs. For a negative terminal cutoff this is automatic on
  a compact space. The contraction hypothesis above must still hold.
  `Recurrent.Tower.partial_formula` drops the terminal block hypothesis
  and computes the partial entropy $h_q$.

### How the partitions are constructed

On a common invariant conull set $E\subset U$ the atom through $x$ is
exactly the intersection of $E$, its past fibre and $W_{\tau_i}(x)$.
The labels distinguish all points outside $E$. There is no uniform tube
gap in this construction.

1. A [past visit](LedrappierYoung/ReturnEnvelope.lean) gives a measurable
   contraction prefactor at a typical centre. On [compact pieces](LedrappierYoung/PastCover.lean)
   where the past is continuous, [closed sections](LedrappierYoung/LeafSections.lean)
   encode the intersections, even if the prefactor varies along one leaf.
2. A [forward visit](LedrappierYoung/ReturnShrink.lean) shortly before
   time $n$ bounds the entire refined atom at the required exponential
   scale. Its diameter tends to zero almost surely. This gives generation.
3. [BoundedBranches.finite_past](LedrappierYoung/Reset.lean) marks returns
   to a single symbol of positive probability and records the index of
   each successor in its local list. A sufficiently remote mark starts
   the decoding of any finite segment of the past. This finite alphabet
   recovers the countable past almost surely, without an entropy assumption
   on the original symbol. The [entropy endpoint](LedrappierYoung/PastEndpoint.lean)
   is unchanged by the exceptional set.

### Choosing the observation

[Geometry.adaptive_formula](LedrappierYoung/AdaptiveFormula.lean) also
constructs the observation. Its [geometric inputs](LedrappierYoung/LocalGeometry.lean)
use backward tracking inside balls of prescribed radii $\rho(T^{-n}x)$.
The [moving chart estimate](LedrappierYoung/ChartDecay.lean) bounds fast
and slow components of a chord in opposite time directions. A
[cone argument](LedrappierYoung/CrossStep.lean) turns those one-step
bounds into the contraction required on a block.

The adaptive version assumes a Lipschitz transformation and an ambient
bi-Lipschitz embedding into a finite-dimensional real coordinate space
with inverse Lipschitz constant $J$. A nonnegative measurable log cost
$c$ satisfies $J2^{-\lfloor c(x)\rfloor}\le\rho(x)$, has bounded changes
per iterate and is Lipschitz along $W_s$ with a centre-dependent constant
whose logarithm is integrable. No integrability of $c$ itself is needed.

The proof [rounds the cost](LedrappierYoung/LevelCut.lean), chooses a
[shifted dyadic grid](LedrappierYoung/AdaptiveGrid.lean) and proves
[backward boundary clearance](LedrappierYoung/AdaptiveClearance.lean).
For $0<s<\min_{1\le i\le q}\chi_i$ and $\max(s,\tau_i)\le b<\chi_i$,
[relative subordination](LedrappierYoung/RecurrentTower.lean) means that
the atom lies in $W_b(x)$ and contains a neighbourhood in $E\cap W_b(x)$
for the distance $\sup_{n\ge0}e^{bn}d(T^{-n}x,T^{-n}y)$, at almost every
centre. With a uniform lower bound on the radii, `Geometry.finite_formula`
uses a finite observation without the embedding or log cost.

### A full example

[ShiftExample.recurrent_binary](LedrappierYoung/RecurrentBinary.lean)
starts with any ergodic joining of the square of a two-sided binary shift
and a two-sided binary shift. It constructs a common observation and the
two levels by recurrence. The [block estimates](LedrappierYoung/RecurrentShift.lean)
and [two real coordinates](LedrappierYoung/RecurrentDigits.lean) give
$\chi_1=\log 4$, $\chi_2=\log 2$, $0\le\delta_1\le1$ and
$0\le\delta_2-\delta_1\le1$. This example uses uniform blocks.

## Fast plaques and the first increment

[Fast.exists_conformal_fast](LedrappierYoung/TangentRank.lean) constructs
an increasing, generating partition of a compact metric system with an
ergodic probability. It is locally subordinate to the fast contracting
sets defined by backward distances. Write $h_1$ for its one-step partial
entropy and $\chi_1=\int\varphi\,d\mu>0$. Its conditional laws are
exact dimensional with a common dimension $\delta_1$, and

$$
h_1=\chi_1\delta_1,\qquad 0\leq\delta_1\leq m,\qquad h_1\leq m\chi_1.
$$

The fast direction can be a proper part of the unstable set. The
hypotheses are as follows.

* The transformation is invertible with continuous inverse. For fixed
  $0<r<1$ and $s>r$, put $d_j=d(T^{-j}x,T^{-j}y)$. At a fixed scale $R$
  every pair with $d_0,d_1\le R$ satisfies the [two-step test](LedrappierYoung/TwoStep.lean)

  $$
  d_1>r d_0\quad\Longrightarrow\quad d_2\ge s d_1.
  $$

  The partition scale $D>0$ satisfies $2D/r\le R$. The cutoff $r$ is
  used for plaque membership and may differ from $\exp(-\chi_1)$.
* An isometric embedding into a finite-dimensional real normed space
  intertwines the dynamics with a $C^1$ map $F$. At almost every centre
  the derivative acts conformally on a nonzero subspace $U_x$ of rank
  at most $m$, with factor $\exp(\varphi(x))$. The log factor is integrable
  and bounded below. Individual steps may contract.
* For pairs with $d_0\le D$ and $d_j\le d_0r^j$ for all $j$, the chord
  from the centre $x$ is approximated by a vector in $U_x$, with error
  at most $d_0\omega(d_0)$ for a common modulus tending to zero. This
  is a geometric assumption. The theorem does not construct $U_x$.

[Conformal.lean](LedrappierYoung/Conformal.lean) derives the logarithmic
distance estimate from the derivative. The
[distortion estimate](LedrappierYoung/Distortion.lean) uses Cesàro
convergence, so no Hölder exponent is required. To bound dimension,
the proof selects a positive outer mass patch on which a single
[linear projection](LedrappierYoung/Projection.lean) has a Lipschitz
inverse. No parametrization of the leaf is assumed.

## From the fastest plaque to a flag

[Fast.exists_tower](LedrappierYoung/FastFlag.lean) uses a finite list
of cutoff rates in **fast-to-slow** order. The geometric input is a gap
between two sizes of each backward tube. A sufficient local condition is
[exists_tower_of_twoStep](LedrappierYoung/TwoStep.lean). A single finite
observation is chosen with boundary clearance in both time directions.
The partition at each level records its past and the corresponding
[closed tube section](LedrappierYoung/FastPartition.lean) in the current
cell. One new symbol refines every level. No tower of symbol factors is
assumed here.

* [Tower.common_cylinders and Tower.first_exact](LedrappierYoung/FastDimension.lean)
  identify the cylinder tests inside each finer atom and give the first
  exact dimension from a one-step logarithmic estimate.
* The separate hypothesis `Full` identifies the last level with the finite
  past and gives KS entropy. It is unnecessary for the first increment.
  [Tower.formula_of_transverse](LedrappierYoung/FastDimension.lean) then
  requires relative mass comparisons only between positive levels.
* [ShiftExample.shift_square](LedrappierYoung/FastExample.lean) verifies
  the construction on two joined shifts. The fast label fixes the entire
  slow coordinate in addition to the common past.
* [PlaqueRank.lean](LedrappierYoung/PlaqueRank.lean) bounds cumulative
  dimensions from local charts and derives the weighted entropy inequality
  and its equality case for strictly decreasing rates. It also gives
  separate rank bounds in the two-speed product model.
  [CodeBound.lean](LedrappierYoung/CodeBound.lean) bounds an individual
  increment when finite transverse observations of the stated cardinality
  retain the fine conditional cylinder probability up to a subexponential
  loss. The chart criterion below uses a direct estimate of transverse cell masses.

## Exact dimensions from transverse charts

[Tower.formula_of_charts](LedrappierYoung/ChartFlag.lean) treats every
level of an ergodic fast tower on a compact metric space. Write $L_0$ for
the partition into points and $h_0=\delta_0=0$. Under the hypotheses
below the conditional laws on $L_i$ are almost surely exact dimensional
with dimension $\delta_i$. For $1\le i\le q$ the theorem gives

$$
h_i-h_{i-1}=\chi_i(\delta_i-\delta_{i-1}),\qquad
0\le\delta_i-\delta_{i-1}\le m_i,\qquad
h_\mu(T)=h_q=\sum_{j=1}^q\chi_j(\delta_j-\delta_{j-1}).
$$

The tower supplies the common finite observation. The rates $\chi_i$ are
positive, and `Full` is required at the last level. In addition we use
[finite families of padded partitions](LedrappierYoung/Mesh.lean), proved
to exist on compact doubling spaces and compact ultrametric spaces. At
each step set $F=L_{i-1}$ and $L=L_i$.

* [Outer size](LedrappierYoung/ChartCompare.lean). For each $\eta>0$,
  almost every $x$ lies in one of countably many measurable pieces $V$
  on which, for all large $n$, every $y\in V$ with $L(T^n y)=L(T^n x)$
  satisfies $d(x,y)<\exp(-n(\chi_i-\eta))$. A cutoff
  $\rho_i\le e^{-\chi_i}$ suffices even on the whole space.
* [Transverse coordinates](LedrappierYoung/HolderBound.lean). For each
  $r>\chi_i$ choose a chart as in the next section with $m=m_i$. It must
  be constant on fine atoms. For some $0<\alpha\le1$ require
  $\int\varphi\,d\mu<\alpha r$. Almost every $x$ lies in one of countably
  many measurable pieces $K$ on which
  $\|\pi(y)-\pi(x)\|_\infty\le C_x d(y,x)^\alpha$ for $y\in K$ in the
  same coarse atom. The chart, exponent and pieces may vary with $r$.
  The chart's dynamical expansion estimate still holds on its conull
  domain. The piecewise restriction applies to the spatial Hölder bound.

At the first level the chart separates points within each plaque on its
conull domain. This route needs no conformality. Alternatively,
[Tower.formula_of_holder](LedrappierYoung/GeometricFlag.lean) uses the
earlier logarithmic secant estimate at level one and gives rank bounds
for the subsequent increments. Its special case `formula_of_adapted`
uses pointwise Lipschitz charts and outer size bounds on whole atoms.

### Proper subflags and a single step

[Tower.partial_formula](LedrappierYoung/PartialFlag.lean) drops `Full`.
The same sum then computes $h_q$, the partial entropy on the last chosen
plaque. It need not exhaust KS entropy.

[HolderBound.increment and partial_flag](LedrappierYoung/PartialFlag.lean)
also work with given nested measurable labels, without a tube gap,
compactness or a generating hypothesis. In addition to ergodicity, the
mesh, size and chart conditions, assume that each adjacent pair admits
a common finite observation $P$ such that, for both labels $B$ of the pair,

$$
B(Tx)=B(Ty)\quad\Longleftrightarrow\quad
B(x)=B(y)\ \text{and}\ P(x)=P(y).
$$

The observation can vary across pairs. [RefinesBy.word_rate](LedrappierYoung/LabelStep.lean)
identifies the conditional word rates with the actual partial entropies.
Starting at any label with almost sure local dimension $d$ at the centre,
the conditional laws at level $i$ are exact dimensional with dimension

$$
d+\sum_{j=1}^i\frac{h_j-h_{j-1}}{\chi_j}.
$$

This applies from the point partition with $d=0$, or after an initial
segment treated by a different argument. The recurrent construction above provides such labels and a common
refinement symbol under its block assumptions.

### Why the mass comparisons follow

Write $A_n,B_n$ for the probabilities of the common word conditioned on
$F,L$ respectively. A [prediction argument](LedrappierYoung/Forecast.lean)
uses the prefix already read, a transverse cell $S_n$, and a correction
of arbitrarily small entropy. The resulting weights of distinct words
in one fibre [sum to at most one](LedrappierYoung/TreeWeight.lean).
A [conditional Kraft estimate](LedrappierYoung/Kraft.lean) and Birkhoff's
theorem give the [pointwise bound](LedrappierYoung/WindowChart.lean)
$\mu_x^L(S_n) A_n\le e^{n\eta} B_n$ eventually for each $\eta>0$ when
the cell resolves the transverse coordinate at the required rate.

For any sequence of finite observations, [Block.density](LedrappierYoung/BlockDensity.lean)
shows that restricting the observed cell to a fixed measurable piece
containing the centre costs at most a factor $(n+1)^2$ eventually, almost
surely. This applies both to words and to metric partitions. Combining
it with [changes of conditioning](LedrappierYoung/MassRatio.lean) gives
[both comparisons](LedrappierYoung/BallSandwich.lean). For the fine and
coarse conditional ball masses $u,v$ at a typical centre there are
$r_n,s_n=e^{-n\chi_i+o(n)}$ and $c_n=e^{o(n)}$ with

$$
u(r_n)B_n\le c_n v(s_n)A_n,\qquad
v(r_n)A_n\le c_n u(s_n)B_n.
$$

[HolderBound.relative](LedrappierYoung/ChartCompare.lean) proves these
inequalities. Applying the [rate argument](RateBridge.lean) successively
then determines every dimension.

### An ergodic joining with two speeds

[ShiftExample.binary_exact](LedrappierYoung/BinaryFormula.lean) starts
with any ergodic invariant probability for the product of the square of
a two-sided finite-alphabet shift and a binary shift. It constructs the
tower and proves the full two-level formula for that tower, with
$\chi_1=\log 4$, $\chi_2=\log 2$ and $0\le\delta_2-\delta_1\le1$.
The two factors may be dependent.

## Bounding one transverse entropy increment

For two consecutive positive levels write $F=L_i$ for the fine label and
$L=L_{i+1}$ for the coarse label. Under the chart hypothesis below,
[Tower.transverse_entropy](LedrappierYoung/TransverseRank.lean) proves

$$0 \le h_{i+1}-h_i \le m\chi.$$

Here $h_i$ is the supremum defining partial entropy. The proof works on a
proper subflag of an ergodic tower, before establishing any conditional
dimension. Once the entropy–dimension identity holds and $\chi>0$ is the
corresponding exponent, `Tower.transverse_rank_of_step` gives
$0\le \delta_{i+1}-\delta_i\le m$.

For each $r>\chi\ge 0$, [TransverseBound](LedrappierYoung/TransverseChart.lean)
asks for a Borel coordinate $\pi:X\to[-1,1]^m$ and integrable functions
$\varphi,\psi$ with $\int\varphi\,d\mu<r$. On a conull set, the pair
$(L,\pi)$ must determine $F$. For points of that set with $L(Tx)=L(Ty)$
and $\|\pi(x)-\pi(y)\|_\infty<e^{-|\psi(x)|}$, the required estimate is

$$\|\pi(Tx)-\pi(Ty)\|_\infty
\le e^{\varphi(x)}\|\pi(x)-\pi(y)\|_\infty.$$

A fixed chart with mean log expansion at most $\chi$ suffices. The proof
also allows the chart to change with $r$.

1. [Grid](LedrappierYoung/TransverseGrid.lean) records $\pi(x)$ at precision
   $e^{-nr}$ using at most $(3e^{nr})^m$ codes.
2. [Envelope](LedrappierYoung/TransverseEnvelope.lean) controls all partial
   sums of $\varphi$ and the endpoint loss $|\psi(T^j x)|$ on a common
   large set. This keeps the pairs inside the admissible radii at every step.
3. [Separation](LedrappierYoung/Separation.lean) approximates conditioning
   on $F$ by a finite test. On a large set a single positive resolution
   suffices to read this test in every coarse fibre.
4. [Recovery](LedrappierYoung/TransverseRecovery.lean) bounds the remaining
   uncertainty at each time. The chain rule charges the initial code only
   once. The good sets for reading the test may differ at each time.

[ShiftExample.binary_shift_square](LedrappierYoung/BinaryExample.lean)
checks the hypotheses for every ergodic joining of the square of a finite
alphabet shift with a binary shift. The coarse past already specifies the
slow past. The [binary coordinate](LedrappierYoung/BinaryCoordinate.lean)
encodes the slow future in any base $b>2$. Letting $b$ decrease to two
gives $h_2-h_1\le\log 2$ without any independence assumption.

## Other results

| Entry point | Inputs and conclusion |
| --- | --- |
| [Nonuniform.exists_exact](LedrappierYoung/Nonuniform.lean) | A compact metric system with an ergodic invariant probability, an integrable expansion observable of positive mean and two orbitwise distortion bounds on backward-close pairs. Constructs a generating increasing partition with exact conditional dimension $h_\mu(T)/\int\varphi\,d\mu$. |
| [product_bounds](LedrappierYoung/Bounds.lean) | An arbitrary ergodic joining of two compact metric systems satisfying the specified forward and backward estimates. Gives both conditional dimensions, their projections, and bounds by the marginal dimensions. |
| [shift_square](ConditionalDimension.lean) | A concrete application to the square of a two-sided shift joined with a shift. The expansion rates are $\log 4$ and $\log 2$. |
| [Flag.formula](LedrappierYoung/Formula.lean) | A finite alphabet with a nested tower of factors ending in the full symbol. One pair of metric inclusions for the full past gives generation, all conditional dimensions, partial entropies and the weighted entropy formula. |
| [Flag.symbolic_formula](LedrappierYoung/SymbolicMetric.lean) | Derives those inclusions from bounds on distances in terms of individual symbol disagreements. |
| [Flag.mixed_rate and Flag.exact](LedrappierYoung/ManyRates.lean) | The conditional mass exponent for any finite tower of nested observations. Two metric inclusions give exact dimension on the past partition. |
| [finite_flag](FiniteFlag.lean) | A separate reduction for increasing, generating standard Borel labels, assuming a finite past at the last level and [relative mass comparisons](RateBridge.lean) between adjacent levels. |

For a conditional measure, **exact** includes the almost-everywhere local
dimension and both definitions of Hausdorff dimension using full sets and
positive-measure sets. All logarithms are natural.

## Two rates

Write $h$ for the Kolmogorov–Sinai entropy of the joining and $s$ for the
entropy of its slow marginal. With $\chi_1>\chi_2>0$, the two increments are

$$
\gamma_1=\frac{h-s}{\chi_1},\qquad
\gamma_2=\frac{s}{\chi_2}.
$$

The fast conditional measure has dimension $\gamma_1$. The full conditional
measure has dimension $\gamma_1+\gamma_2$, and its projection to the slow
coordinate has dimension $\gamma_2$. Each increment is at most the lower
Hausdorff dimension of the corresponding marginal. The proof allows
dependence between the coordinates.

## Many rates

Here the indices run **from slow to fast**, with $0<\chi_0\le\cdots\le\chi_m$.
Let $H_i$ denote the entropy rate of the $i$-th factor process. Record its
first $\lfloor n\chi_0/\chi_i\rfloor$ future symbols. Condition on the entire
past of the original finite observation, including the present. For almost
every centre the resulting mixed word $D_n$ satisfies

$$
\lim_{n\to\infty}\frac{-\log\mu_x^{\rm past}(D_n(x))}{n}
=\chi_0\left(\frac{H_0}{\chi_0}+
\sum_{i=1}^m\frac{H_i-H_{i-1}}{\chi_i}\right).
$$

The [likelihood estimate](LedrappierYoung/Likelihood.lean) controls the
effect of extra conditioning with a polynomial loss. Three uses of that
estimate [insert an intermediate word](LedrappierYoung/Insertion.lean).
Induction then proves the formula. No independence or mixing is assumed.

To read the expression in parentheses as a dimension, the mixed word inside
the past atom must contain and be contained in balls with radii
$\exp(-n\chi_0+o(n))$, relative to the atom. The probability result is
independent of these inclusions.

### Partial dimensions

Assume the last factor is the full symbol. Define $D_i$ by stopping the sum
in parentheses at level $i$. In addition to the full past, fix the entire
future of factor $i$. This gives an increasing partition with partial entropy
$H_m-H_i$ and exact conditional dimension $D_m-D_i$. The proof
[changes the conditioning](LedrappierYoung/FullWord.lean) and shows that
[the same mixed cells work at every cut](LedrappierYoung/Cuts.lean).
Shrinking diameters also imply generation on a conull set.

The increments $\gamma_0=D_0$ and $\gamma_i=D_i-D_{i-1}$ for $i\ge 1$
are nonnegative. Their weighted sum is the Kolmogorov–Sinai entropy

$$h_\mu(T)=\sum_{i=0}^{m}\chi_i\gamma_i.$$

One sufficient metric condition is comparability of distance on a past
atom with the largest weight of any future symbol disagreement. The
weights may depend on the centre and decay at different logarithmic
rates for different factors. See [SymbolicMetric](LedrappierYoung/SymbolicMetric.lean)
for the precise upper and lower bounds.

## A criterion for a neutral transverse direction

[Data.formula_of_neutral](LedrappierYoung/NeutralTower.lean) gives a second
way to finish a recurrent flag. It replaces the terminal contraction
block by estimates on a transverse coordinate. This is a conditional
result for the mixed spectrum case. The recurrent blocks and coordinates
for the positive levels are still required. The argument for
[all spectra](#the-last-positive-level-in-the-presence-of-a-zero-exponent)
allows the auxiliary observation to vary with the coding slope.

Write $P$ for the observed past, $F$ for the final fast partition and
$t$ for the cutoff of the last positive level. The observation can be
countable with uniformly bounded branching. The new hypothesis
`NeutralSections` asks for a fixed $f>\max(0,t)$ and, for arbitrarily
narrow bands $[-\varepsilon,\varepsilon]$ around zero, a bounded
measurable coordinate $\pi$ with values in a fixed finite dimension.
For a pair in a common past put $D=d(\pi x,\pi y)$ and
$d_k=d(T^{-k}x,T^{-k}y)$. On sets of arbitrarily large measure the
required bounds are

$$
\begin{aligned}
d_k &\le C(e^{\varepsilon k}d_0+e^{-fk}),\\
d_k &\le C(e^{\varepsilon k}D+e^{-fk}),\\
D &\le Ce^{\varepsilon k}(d_k+e^{-fk}).
\end{aligned}
$$

The proof has three parts.

1. If $D=0$, the second bound gives fast backward convergence.
   A summable choice of exceptional measures gives a common conull
   set on which $P$ and $\pi$ together determine $F$.
2. [Comparing the two endpoint chords](LedrappierYoung/NeutralWindow.lean)
   at time $-n$ bounds the tracking error at times $j\le n$ by a
   constant times $e^{(3\varepsilon-p)n}+e^{(2\varepsilon-f)n}$
   for initial precision $e^{-pn}$ and matching pasts at time $j$.
   Given any $p>0$, choose $3\varepsilon<p$ and $2\varepsilon<f$.
3. [Entropy recovery](LedrappierYoung/NeutralRecovery.lean) works even
   when the coarse past does not generate. Adjoin the cell memberships
   of any finite test partition to the finite encoding of the past.
   The same transverse code still works after this refinement. If the
   code costs $c$ per step, the test has entropy rate at most $h(F)+c$.
   Taking $c=p\dim(\pi)$ to zero proves the
   [endpoint equality](LedrappierYoung/NeutralEndpoint.lean).

## Further geometric questions

The theorem gives C¹ local representatives at regular centres. It does
not identify each previously chosen metric parametrization with a smooth
one or construct a jointly measurable family of the manifold embeddings.
The volume theorem uses C¹ disk exhaustions, ambient Hausdorff measure
and the equivalent coordinate null sets. A separate immersed-manifold
structure on each leaf, a regular density formula without additional
hypotheses and the Pinsker-algebra theorem are outside these statements.

## Build and audit

Use Lean 4.36.0 through elan. The manifest pins mathlib,
[lean4-ergodic-theory](https://github.com/marcmorningstar/lean4-ergodic-theory),
[lean4-smooth-dynamics](https://github.com/jiesongzhang/lean4-smooth-dynamics)
and [lean4-pesin-theory](https://github.com/jiesongzhang/lean4-pesin-theory/tree/f2ae8995925e3b66c8f1324bca45a9752fb1ce2c).

```sh
(cd Vendor && sha256sum -c SHA256SUMS)
lake exe cache get
lake build
lake env lean -DwarningAsError=true test/Axioms.lean
```

Import `LedrappierYoung` for all results. The audit checks every declaration
in the listed project and vendored modules, including private helpers.
It prints the axiom dependencies of the main theorems and allows only `propext`, `Classical.choice` and `Quot.sound`.
The reused partition and entropy modules retain the `InvariantGraphs` namespace.

## Reference and provenance

F. Ledrappier and L.-S. Young, *The metric entropy of diffeomorphisms, Part I.
Characterization of measures satisfying Pesin’s entropy formula*, Annals of
Mathematics 122 (1985), 509–539. [DOI 10.2307/1971328](https://doi.org/10.2307/1971328).

F. Ledrappier and L.-S. Young, *The metric entropy of diffeomorphisms, Part II.
Relations between entropy, exponents and dimension*, Annals of Mathematics
122 (1985), 540–574. [DOI 10.2307/1971329](https://doi.org/10.2307/1971329).

The finite recovery argument was motivated by Yao Tong's
[Common invariant measures and minimality for circle maps](https://arxiv.org/abs/2612.26904)
and its [Lean formalization](https://github.com/yao-tong-523/Lean-for-Common-invariant-measures-and-minimality-for-circle-maps).
The [conditional entropy lemmas](https://github.com/jiesongzhang/lean4-smooth-dynamics/tree/99e1b8347d9fc008fee1f16cffbc23622464620f/SmoothDynamicsErgodic)
were proved independently with natural logarithms.

This project uses AI-assisted proofs and documentation. Lean checks the stated
theorems. See the [statement review](SEMANTICS.md) for the comparison with
the original partitions, leaf metrics and nonergodic quantifiers.
Released under [Apache-2.0](LICENSE).
