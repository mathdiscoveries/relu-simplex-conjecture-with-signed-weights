# The ReLU simplex conjecture with signed weights

This Lean 4 package studies the limiting frame problem in
[Amani, Bombari, Mondelli, Pukdee and Rini, §V](https://arxiv.org/abs/2205.08199v4).
The [mathematical statements](sources/target.md) and [proof](sources/proof.md)
also cover signed measures and random finite targets.
Lean proves 11 of the 11 compared theorems.

## Proved results

For an ordered list of M ≥ 2 unit vectors in real dimension d ≥ 1, form the
Gram matrix G of the corresponding ReLU features under standard Gaussian input.
Let E_M be the energy of the uniform regular simplex with M vertices.
`ReLUSimplex.frame_objective` proves
```math
0 < \mathbf 1^\top G^+\mathbf 1
 = \left(\min_{\sum_i x_i=1} x^\top G x\right)^{-1}
 \le E_M^{-1}.
```
The minimum allows every real coefficient vector of mass one. The result
includes singular matrices. Equality in the upper bound holds precisely
when every off-diagonal inner product is −1/(M−1). The minimizing weights
are then uniquely uniform.

For each positive integer p, `attainment` proves in dimension d ≥ 1 that
both simplex existence and the existence of an admissible signed measure
of energy E_p are equivalent to d ≥ p−1. Admissibility requires mass one,
both Jordan parts concentrated on unit vectors, and at most p points
carrying the positive part. Theorem `signed_bound` bounds the Gaussian
second moment below by E_p and characterizes equality. It permits a diffuse
negative part of arbitrary finite mass. The equality family at p ≥ 3 consists
of the uniform simplex measure scaled by 1 + τ minus its reflection scaled by
τ, for τ ≥ 0. For p = 1 and p = 2 take τ = 0.

`positive_weights` gives the bound for lists of unit vectors of arbitrary finite
length, paired with real weights of sum one with at most p positive entries. At exactly p slots it
identifies the unique weights and required Gram entries for equality.
`list_equality` treats all lengths by combining weights at coincident sites.

For M ≥ 2, 1 ≤ p ≤ M, d ≥ max(1,p−1) and nonzero target mean,
`clipped_optimum` gives the minimum and equality conditions for the limiting
loss of M unit directions under a symmetric coefficient box and a budget of
p coefficients strictly aligned in sign with the target mean. The box may
have radius zero or infinity.

`strict_decrease` proves E_q < E_p whenever 1 ≤ p < q.
`gaussian_kernel` and `gaussian_energy` identify the two-feature expectation
and the second moment of any finite real weighted sum of unit ReLU features
with their kernel formulas in dimension d ≥ 1.

### Random finite targets

`finite_targets` concerns targets with N neurons and students with M neurons,
where 2 ≤ M < N and d ≥ M−1. The target directions are independent samples
from a centered law on the unit sphere. For every fixed unit vector, the
projection of a direction on it has subgaussian norm at most σ/√d. The target
weights are independent samples from one common law and are independent of the
directions. This law has mean μ ≠ 0, and its samples have absolute value at most
A almost surely. Here A, σ and t are
positive. One numerical constant C works for all sizes, laws and values of t.
For each experiment and each t there is one event, of probability at least
1 − 3exp(−t²/2) − exp(−d), on which the following hold together.

* For two regular simplices with M vertices and the same coefficients in
  [−B,B], with B ≥ 0 finite, the losses differ by at most
  C·A·B·(σ²/d + t(1+σ)/√N). The minima over this box are attained and
  satisfy the same bound.
* Take any such simplex with every coefficient equal to the clipped mean
  for the box radius B, where B may be zero, positive or infinite. Its loss
  exceeds the infimum over students in the box by at most
  C·A²·(σ²(1/d + 1/N) + t²/N), and is never below that infimum. The
  students have arbitrary unit directions for M ≥ 3 and form antipodal pairs
  for M = 2.
* For M = 2 and arbitrary pairs of unit directions the same comparison holds
  with the additional term C·A²·(t/√N)^(3/2).

`sharp_rates` gives lower bounds for 2 ≤ M < N and even d ≥ 2M. It provides a
finitely supported direction law satisfying the assumption with σ = 4 and a
fixed reference simplex. The target weights are all equal to one. Every
coefficient of the reference is the clipped mean for μ = 1 and the box radius B,
which lies in the box. For every sample from the support and every B ≥ 1,
including infinity, some other regular simplex with these same coefficients
lowers the loss by at least (1/d + 1/N)/200. Hence the gap in the second bound
above is at least as large. For M = 2 there is an event of probability at least
1 − 16/d on which, for every such B, the gap to the infimum over arbitrary
pairs is at least (1/d + N^(−3/4))/200.

These statements bound loss gaps. They do not assert that a simplex is exactly
optimal for a realized target.

## Package status

All eleven theorems listed in `comparator.json` have library proofs.
[Proof correspondence](sources/lean-proof.md) records the arguments used and
where they differ from the written proof. [BARRIERS.md](BARRIERS.md) records
that no obligation is left open and that no external hypothesis is assumed.
`Challenge.lean` holds the specifications with placeholder proofs.
`Solution.lean` imports the implementation, including named sanity tests.
`ReluSimplexConjectureWithSignedWeights/Verify.lean` prints the axioms of
the 359 public theorems declared by name in the library and in `Sanity.lean`,
including the eleven compared theorems. That list leaves out three private
theorems in `Sanity.lean`, an instance without a name in `Atoms.lean`, which
says that the measure `positivePart` is finite, and the theorems that Lean
generates from the definitions. The listed theorems use the standard axioms
only, namely `propext`, `Classical.choice` and `Quot.sound`. The library uses Lean and Mathlib v4.35.0.

## Prior Work and Antecedents

- Mohammad Hossein Amani, Simone Bombari, Marco Mondelli, Rattana Pukdee and Stefano Rini, *[Sharp asymptotics on the compression of two-layer neural networks](https://arxiv.org/abs/2205.08199v4)*, also at [doi:10.1109/itw54588.2022.9965870](https://doi.org/10.1109/itw54588.2022.9965870). It poses the simplex conjecture for the limiting objective, proves the case M = 2 and bounds the finite-target loss at a fixed coefficient box.
- [Lean 4 formalization of that paper](https://github.com/google-deepmind/formal-papers-2022/tree/main/arxiv/2205.08199) by Google DeepMind. It states the frame conjecture and proves the two-site case.
- Henry Cohn and Abhinav Kumar, *[Universally optimal distribution of points on spheres](https://arxiv.org/abs/math/0607446)*. Section 4 has the supporting-line comparison for charges of one sign.
- *[Three-point bounds for energy minimization](https://arxiv.org/abs/1103.0485)*, `arXiv:1103.0485`. Bounds for the energy of point configurations.
- *[Energy on spheres and discreteness of minimizing measures](https://arxiv.org/abs/1908.10354)*, `arXiv:1908.10354`. Energy minimization over probability measures on the sphere.
- *[Good Subnetworks Provably Exist: Pruning via Greedy Forward Selection](https://arxiv.org/abs/2003.01794)*, `arXiv:2003.01794`. Bounds for the empirical loss of greedily selected subnetworks.
- *[Classifying minimum energy states for interacting particles: Spherical Shells](https://arxiv.org/abs/2107.11718)*, `arXiv:2107.11718`. Energy minimization for particles with attractive and repulsive power laws.
- Sergiy V. Borodachov, Peter G. Boyvalenkov, Peter D. Dragnev, Douglas P. Hardin, Edward B. Saff and Maya M. Stoyanova, *[Energy bounds for weighted spherical codes and designs via linear programming](https://arxiv.org/abs/2403.07457)*, `arXiv:2403.07457`. Linear programming bounds for the off-diagonal energy with positive weights. The affine case recovers the positive-weight comparison proved (for nonnegative weights, p ≥ 2) in `positive_energy`, which `positive_weights` extends to signed weights.
- *[Convex-Geometric Error Bounds for Positive-Weight Kernel Quadrature](https://arxiv.org/abs/2605.05705)*, `arXiv:2605.05705`. Upper bounds for the approximation error with positive quadrature weights.
- *[Finite-rank rigidity and Nash-curve discreteness for correlation potentials](https://arxiv.org/abs/2610.40475)*, `arXiv:2610.40475`. Support structure of minimizing measures for powers of polynomial potentials.
- *[Absolute minima of potentials of a certain class of spherical designs](https://doi.org/10.1007/978-3-031-95551-8_5)*, `doi:10.1007/978-3-031-95551-8_5`. Minima of the potential function of a given spherical design.
- *[Generation of energy-minimizing point sets on spheres and their application in mesh-free interpolation and differentiation](https://doi.org/10.1007/s10444-019-09726-5)*, `doi:10.1007/s10444-019-09726-5`. Energy of point sets with equal weights.
- *[Fixed-strength spherical designs](https://doi.org/10.1137/25m1739790)*, `doi:10.1137/25m1739790`. Minimum size of spherical designs.
- Henry Cohn and Abhinav Kumar, *[Universally optimal distribution of points on spheres](https://doi.org/10.1090/S0894-0347-06-00546-7)*, J. Amer. Math. Soc. 20 (2007), 99-148, `doi:10.1090/S0894-0347-06-00546-7`.
- V. A. Yudin, *[Minimum potential energy of a point system of charges](https://doi.org/10.1515/dma.1993.3.1.75)*, Discrete Math. Appl. 3 (1993), 75-81, `doi:10.1515/dma.1993.3.1.75`. Linear programming energy bound for unequal charges of one sign, as quoted in Henry Cohn and Abhinav Kumar, Section 4 (p. 121; original not read).
- Sergiy V. Borodachov, Peter G. Boyvalenkov, Peter D. Dragnev, Douglas P. Hardin, Edward B. Saff and Maya M. Stoyanova, *[Bounds on energy and potentials of discrete measures on the sphere](https://arxiv.org/abs/2412.07442)*, `arXiv:2412.07442`, Expo. Math. 44 (2026), 125712, [doi:10.1016/j.exmath.2025.125712](https://doi.org/10.1016/j.exmath.2025.125712). The simplex bound for kernels f((x.y)^2) with nonnegative weights.
- Abhijeet Mulgund, *[Stochastic domination of Gaussian maxima by the regular simplex](https://arxiv.org/abs/2609.28452)* (2026), `arXiv:2609.28452`. The simplex is extremal for the maximum of standard Gaussian variables.
- Youngmin Cho and Lawrence K. Saul, *[Kernel methods for deep learning](https://papers.nips.cc/paper/2009/hash/5751ec3e9a4feab575962e78e006250d-Abstract.html)* (2009). Closed form of the arc-cosine kernel.
- Roman Vershynin, *[High-dimensional probability](https://doi.org/10.1017/9781108231596)* (2018), `doi:10.1017/9781108231596`. Hoeffding and bounded differences inequalities.
- Ryan William Matzke, *[Problems with a lot of potential: energy optimization on compact spaces](https://www.ryanmatzke.com/pdfs/Ryan%20William%20Matzke%20Dissertation.pdf)* (2021). Comparison of a measure with constant potential against normalized signed measures, without a bound on the number of positive sites.

Discovered by Tyler B. Hughes and AI systems. No human mathematician has yet
refereed the proof. Released under the Apache 2.0 license.

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
