# Ledrappier–Young in Lean 4

[![Lean](https://github.com/jiesongzhang/lean4-ledrappier-young/actions/workflows/lean.yml/badge.svg)](https://github.com/jiesongzhang/lean4-ledrappier-young/actions/workflows/lean.yml)

**Work in progress.** The target is the entropy–dimension formula for smooth
diffeomorphisms. The results below cover metric models and reductions with
explicit geometric hypotheses. The general smooth theorem is open in this project.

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
  loss. The existence of such observations in general is still open here.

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

## Remaining smooth case

The uniform tube gap and the two-step test have yet to be replaced
by estimates on nonuniform Pesin blocks. One also needs to connect the
cutoffs, tangent directions and mean rates to the Oseledets splitting, and
handle a fastest block with several directions without conformality.
The principal difficulty after the first increment is to prove transverse
mass comparisons and the individual multiplicity bounds for consecutive
positive levels. Cumulative rank bounds alone do not give those individual
bounds.

## Build and audit

Use Lean 4.36.0 through elan. The manifest pins mathlib,
[lean4-ergodic-theory](https://github.com/marcmorningstar/lean4-ergodic-theory)
and [lean4-smooth-dynamics](https://github.com/jiesongzhang/lean4-smooth-dynamics).

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true test/Axioms.lean
```

Import `LedrappierYoung` for all results. The audit checks the dependencies
of project declarations against `propext`, `Classical.choice` and `Quot.sound`.
The reused partition and entropy modules retain the `InvariantGraphs` namespace.

## Reference and provenance

F. Ledrappier and L.-S. Young, *The metric entropy of diffeomorphisms, Part II.
Relations between entropy, exponents and dimension*, Annals of Mathematics
122 (1985), 540–574. [DOI 10.2307/1971330](https://doi.org/10.2307/1971330).

This project uses AI-assisted proofs and documentation. Lean checks the stated
theorems. Their relation to the smooth theorem requires mathematical review.
Released under [Apache-2.0](LICENSE).
