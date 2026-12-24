# Search log

> This package omits the external script described here.

Claim: A sharp simplex bound counting only positive weights in ReLU network compression
Pod: arxiv-2205-08199-sharp-asymptotics-on-the-compre-synthesis; role: novelty.
Written with the external script (the literature-search skill).

## Budget

## Searches

| time_utc | engine | pod | role | query | total | returned | out |
|---|---|---|---|---|---|---|---|
| 2026-12-24T14:20:14Z | arxiv |  |  | all:"ReLU" AND all:"compression" AND (all:"simplex" OR all:"equiangular" OR au:Amani) | 3 | 3 | records/20261224T142014Z-arxiv-all-relu-and-all-compression-and-all-sim.json |
| 2026-12-24T14:20:16Z | hexagon |  |  | ReLU compression simplex equiangular tight frame | 0 | 0 | records/20261224T142016Z-hexagon-relu-compression-simplex-equiangular-tig.json |
| 2026-12-24T14:20:18Z | datacite |  |  | Amani AND (conjecture OR ReLU OR "equiangular tight frame") |  | 0 | error: HTTP 502: <h1>Incomplete response received from application</h1> |
| 2026-12-24T14:21:03Z | oeis |  |  | regular simplex energy | 1 | 1 | records/20261224T142103Z-oeis-regular-simplex-energy.json |
| 2026-12-24T14:21:04Z | scholar | arxiv-2205-08199-sharp-asymptotics-on-the-compre-synthesis | novelty | spherical energy minimization regular simplex signed measures positive weights positive definite potential |  | 10 | records/20261224T142104Z-scholar-spherical-energy-minimization-regular-si.json |
| 2026-12-24T14:21:09Z | core | arxiv-2205-08199-sharp-asymptotics-on-the-compre-synthesis | novelty | Gaussian quadrature minimum variance correlated rectified Gaussian variables signed weights | 9059158 | 10 | records/20261224T142109Z-core-gaussian-quadrature-minimum-variance-cor.json |
| 2026-12-24T14:21:15Z | datacite |  |  | Bombari AND (ReLU OR conjecture OR compression) | 3 | 3 | records/20261224T142115Z-datacite-bombari-and-relu-or-conjecture-or-compre.json |
| 2026-12-24T14:21:52Z | scholar | arxiv-2205-08199-sharp-asymptotics-on-the-compre-synthesis | novelty | "Sharp asymptotics on the compression of two-layer neural networks" Amani ReLU |  | 1 | records/20261224T142151Z-scholar-sharp-asymptotics-on-the-compression-of.json |
| 2026-12-24T14:20:55Z | s2 |  |  | cites:arXiv:2205.08199 | 1 | 1 | records/20261224T142055Z-s2-cites-arxiv-2205-08199.json |
| 2026-12-24T14:21:26Z | datacite |  |  | A153054 OR "ReLU compression" OR "2205.08199" | 0 | 0 | records/20261224T142126Z-datacite-a153054-or-relu-compression-or-2205-0819.json |
| 2026-12-24T14:21:54Z | openalex |  |  | Sharp asymptotics on the compression of two-layer neural networks | 6537 | 10 | records/20261224T142154Z-openalex-sharp-asymptotics-on-the-compression-of.json |
| 2026-12-24T14:21:56Z | arxiv |  |  | (au:Bombari OR au:Mondelli OR au:Pukdee OR au:Rini OR au:Amani) AND (all:"network compression" OR all:"pruning" OR all:"compression of two-layer" OR all:"equiangular tight frame") | 2 | 2 | records/20261224T142156Z-arxiv-au-bombari-or-au-mondelli-or-au-pukdee-o.json |
| 2026-12-24T14:22:09Z | openalex |  |  | cites:W4310902995 | 1 | 1 | records/20261224T142209Z-openalex-cites-w4310902995.json |
| 2026-12-24T14:23:02Z | datacite |  |  | Amani AND (ReLU OR "simplex bound" OR "frame conjecture") | 0 | 0 | records/20261224T142302Z-datacite-amani-and-relu-or-simplex-bound-or-frame.json |

## Candidates

| id | engine | source | title | verdict | passage |
|---|---|---|---|---|---|
| C1 | arxiv | arXiv:2205.08199v4 | Sharp asymptotics on the compression of two-layer neural networks | relative | §V “We conjecture that the limit objective (30) is maximized” and “prove the conjecture in the M = 2 case in Lemma 6.” |
| C2 | scholar | 10.1109/ITW54588.2022.9965870 | Sharp asymptotics on the compression of two-layer neural networks (ITW) | relative | “Numerical evidence is provided to support this conjecture.” |
| C3 | web | arXiv:2403.07457v2 | Energy bounds for weighted spherical codes and designs via linear programming | relative | §1 “where wi > 0” and “positive charges (not necessarily equal)”. Theorem 2.1 (4) treats off-diagonal energy. |
| C4 | scholar | arXiv:1908.10354 | Energy on spheres and discreteness of minimizing measures | relative | (1.2) “the set of all Borel probability measures”. |
| C5 | scholar | arXiv:2610.40475 | Finite-rank rigidity and Nash-curve discreteness for correlation potentials | relative | “For every nonconstant real polynomial P of degree k and every positive rational exponent a/b” — support bounds for polynomial powers. |
| C6 | oeis | A153054 | Sporadic universal optima | irrelevant | “exclude infinite subsequences” including “the n+1 points of the simplex”. |
| C7 | arxiv | arXiv:2608.27540 | Towards a mathematical theory of superposition | irrelevant | “support recovery for nearly tight, low-coherence dictionaries” |
| C8 | arxiv | arXiv:1709.01112 | Optimal deep neural networks for sparse recovery via Laplace techniques | irrelevant | “sparse recovery via Laplace techniques” |
| C9 | arxiv | arXiv:2606.09964 | JGRA | irrelevant | “Robustness Assessment in NISQ Noise-Aware Quantum Neural Networks” |
| C10 | s2 | 10.1109/PEEEC67807.2025.00018 | The Prediction on Short-Term Liquidity of Decentralized Finance Driven by Machine Learning | irrelevant | “short-term liquidity depletion” in DeFi protocols. |
| C11 | github | https://raw.githubusercontent.com/kolinhuang0427/open-math-results/main/targets/agrawal-tr97-060-bp-obdd-sat-gap/TARGET.md | agrawal-tr97-060-bp-obdd-sat-gap | irrelevant | Target: Agrawal–Thierauf (1997) — Satisfiability of Bounded-Error Probabilistic OBDDs in Error Range $O(W^{-1/3}) \cap \omega(W^{-1})$ (`agrawal-tr97-060-bp-obdd-sat-gap`) |
| C12 | github | https://raw.githubusercontent.com/kolinhuang0427/open-math-results/main/targets/ambainis-0903.1291-nand-zero-error/TARGET.md | ambainis-0903.1291-nand-zero-error | irrelevant | Target: Zero-Error Quantum Query Complexity of Regular Balanced NAND Formulas (Ambainis–Childs–Le Gall–Tani 2009) |
| C13 | github | https://raw.githubusercontent.com/kolinhuang0427/open-math-results/main/targets/awan-2611.07303-q2/TARGET.md | awan-2611.07303-q2 | irrelevant | Awan et al. (2026) — Convergence, Limit $c_{h,k}$, and Monotonicity of Non-$B_h$ Density (`q:rate`) |
| C14 | github | https://raw.githubusercontent.com/kolinhuang0427/open-math-results/main/targets/beck-1211.2039-interval-pyramid-volume/TARGET.md | beck-1211.2039-interval-pyramid-volume | irrelevant | Target: Conjecture 17 — Volume and $2^i$-Simplex Triangulation of $\mathcal{P}_n(\mathcal{I}_{1,n-i})$ |
| C15 | github | https://raw.githubusercontent.com/kolinhuang0427/open-math-results/main/targets/cmr-1304.5010-mz-vs-irrep-bias/TARGET.md | cmr-1304.5010-mz-vs-irrep-bias | irrelevant | Target: Relating Meka–Zuckerman and Representation-Theoretic $\varepsilon$-Biased Sets over $G^n$ |
| C16 | openalex | https://github.com/google-deepmind/formal-papers-2022/tree/main/arxiv/2205.08199 | Lean 4 formalization of Sharp asymptotics on the compression of two-layer neural networks | relative | EquiangularTightFrame.lean:478–495 “def etfOptimalityConjecture (d M : ℕ) : Prop” and “theorem etfOptimalityConjecture_two (d : ℕ) : etfOptimalityConjecture d 2”. |
| C17 | arxiv | arXiv:2003.01794 | Good Subnetworks Provably Exist: Pruning via Greedy Forward Selection | relative | Proposition 1 “O(1/n) + L∗N” and Theorem 2 “O(1/(min(1, γ)n)2 )” for greedy empirical loss under Assumptions 1 and 1–2 respectively. |
| C18 | web | arXiv:2605.05705 | Convex-Geometric Error Bounds for Positive-Weight Kernel Quadrature | relative | “a convex combination of N i.i.d. samples” — approximation upper bound. |
| C19 | scholar | arXiv:1103.0485 | Three-point bounds for energy minimization | relative | “sharp for seven points in RP^2” — point configurations. |
| C20 | scholar | arXiv:2107.11718 | Classifying minimum energy states for interacting particles: Spherical Shells | relative | “attractive and repulsive exponents” — power-law particle energies. |
| C21 | scholar | https://www.ryanmatzke.com/pdfs/Ryan%20William%20Matzke%20Dissertation.pdf | Problems with a lot of potential: energy optimization on compact spaces | relative | Scholar excerpt “energy IK is well-defined for all finite signed Borel measures” concerns the domain of definition, no positive support bound identified. |
| C22 | scholar | https://search.proquest.com/openview/24e17af843ff231c214f461b6e108abe/1 | Semidefinite Programming Bounds for Energy Minimization on the Sphere | relative | Scholar “k-dimensional volume of the k-simplex” concerns geometry of configurations. |
| C23 | scholar | 10.1007/s10444-019-09726-5 | Generation of energy-minimizing point sets on spheres and their application in mesh-free interpolation and differentiation | relative | “discrete normalized measure μXN ∈ M with equal weights” |
| C24 | scholar | 10.1007/978-3-031-95551-8_5 | Absolute minima of potentials of a certain class of spherical designs | relative | “potential function” of a given design, a different optimization problem. |
| C25 | scholar | 10.1137/25M1739790 | Fixed-strength spherical designs | relative | “minimum possible size of spherical designs” |

## Unavailable

## Not searched
- Unindexed seminar notes, private submissions and paywalled print material were outside the search. The first Amani DataCite query failed with HTTP 502. Revised Amani, Bombari and sequence queries succeeded. Only the five named local targets were supplied for individual review. The six other reported matches were not identified in the brief.

<!-- every source not reached: books in print, paywalled sources, sites that refused -->

## Restatements

A. Spherical potential theory. In every real dimension d≥1 minimize the zonal energy with potential [sqrt(1-t²)+t(π-acos t)]/(2π), t the inner product, over finite signed measures of mass 1 on the unit sphere with at most p positive atoms carrying the whole positive part, arbitrary negative part, for every integer p≥1. The lower bound is 1/2 for one, otherwise [1/2+(p−1)g(−1/(p−1))]/p, strictly decreasing. Equality requires d≥p−1 and a point for one, uniform antipodes for two, or (1+τ) times uniform simplex minus τ times its reflection for p≥3, τ≥0.

B. Gaussian quadrature / probability. For any family Z_v=v·X indexed by that sphere with X standard normal (possibly singular finite correlation matrices), estimate the common mean 1/sqrt(2π) by integrating Z_v^+ with exactly the signed weights and support restrictions in A. Minimum possible variance is bounded below by A's constant minus 1/(2π), with the same attainment and equality rules. For M finite sites the inverse minimum second moment over real unbiased weights is the all-ones quadratic form in the pseudoinverse of the uncentered moment matrix. Search also for fixed-size quadrature and control variates. These translations address the deterministic core. Finite random targets, boxes, confidence and sharp rates are checked separately.

- A, Scholar, “spherical energy minimization regular simplex signed measures positive weights positive definite potential” returned ten records. The closest signed result is Matzke Thm 3.2.5. Web query “weighted spherical codes energy bounds arbitrary weights regular simplex Boyvalenkov” located C3.
- B, CORE, “Gaussian quadrature minimum variance correlated rectified Gaussian variables signed weights” returned ten low-precision records, mostly transcriptional regulation, no match. Web query ‘"signed weights" "simplex" sphere energy minimization signed quadrature kernel’ led to C18, positive convex combinations sampled from a pool. Its O(d/N) approximation upper bound places no lower bound on arbitrary signed estimators.

## Statement comparisons

- C1, C2. The v4 PDF §V gives the candidate value 1/E_M in Lemma 5, optimality for M=2 in Lemma 6, and in Fig. 2 reports agreement to 12 decimal places for M between 5 and 30 after 1000 GD iterations. No certified census. Eq. (21) as printed gives BM err with err = CA[σ_W²/d + t(1+σ_W)/√N], success ≥1−4exp(−t²/16)−2exp(−d). Eq. (19) already controls individual correlations uniformly, relevant to comparing orientations under bounded coefficients. The new part cannot be described as the first orientation estimate. The ITW record still poses the problem. The supplied arXiv metadata gives v4 with empty comment.
- C16. Read the README and source files as text. Lines 478–495 of EquiangularTightFrame.lean define the general comparison and prove the two-site case. Existence of a three-site witness is separate. LimitLossTheorem.lean lines 922–980 give C=220 for the preceding uniform approximation and twice BM err for a feasible comparison ordered by limit loss. Line 1109 gives range membership even for singular G. The README counterexample concerns the missing σ_W² in the paper's Lemma 4. Its repair bounds the quadratic term by 288 A σ_W²(1/d+1/N+1/√(Nd)). This does not refute the ETF claim. No arbitrary signed support result or unrestricted reoptimization estimate is stated.
- C3. In dimension n=d with N distinct sites, h=g, Thm 2.1 bounds off-diagonal energy by f₀−f(1)Σwᵢ² for an admissible polynomial minorant. Restoring the diagonal adds g(1)Σwᵢ². The affine supporting line at s_p for p>2 has nonnegative slope and gives the ordinary positive-weight simplex comparison using Σwᵢ²≥1/p for N≤p. The endpoint p=2 uses g≥0. The paper requires wᵢ>0 summing to one. Mixed signs invalidate the termwise minorant comparison and diffuse subtraction is outside its domain. No reliance on absolute monotonicity of g.
- C21. Matzke Thm 3.2.5 assumes a constant-potential measure and compares against all normalized signed measures under conditional positive definiteness. It has no p-dependent constraint. Thm 8.8.5 maximizes discrete equal-weight energy for N=d+1 and a concave increasing transform of a rotationally invariant polynomial vanishing on collisions. Neither result characterizes the signed antipodal mixtures. C4 and C5 concern probability measures and support structure. C19–20 and C22–25 concern point sets, other potentials or designs.
- No source located gives the full equality list, sign-counted clipping rule, or simultaneous probability 1−3exp(−t²/2)−exp(−d) with the stated unrestricted loss gap, exceptional all-pair N^(−3/4) term at fixed confidence and matching worst-case lower bounds. Searched ‘"ReLU" "simplex" Gaussian optimal approximation compression two layer equiangular teacher student N^-3/4’ and ‘site:arxiv.org "ReLU" "compression" "regular simplex" signed weights arc cosine kernel equiangular conjecture’. This is a literature comparison only.

## Citation and repository walk

- Forward records in refwalk.json screened by title and abstract. Zenodo 24065280 and 24065279 report wound dressing studies, 23139204 antenna transmission data, 25309232 and 25309231 antibiotic resistance reviews. C10 predicts liquidity using on-chain features. These are irrelevant. Both independent citation lookups (S2 and OpenAlex W4310902995) returned C10 alone.
- Backward records in file order, including the two omitted from the displayed list. Trainability and Accuracy concerns SGD convergence of interacting particles. Sparsity in Deep Learning surveys pruning. Deep Neural Networks as Point Estimates studies deep Gaussian processes. 2111.02278 bounds changes of slope between consecutive training inputs by three. C17 bounds empirical training loss of greedy subsets, with bounded smoothness and an additional overparameterization assumption for the faster rate. Neuron Merging compensates for pruned units. 1902.06015 studies SGD mean-field dynamics and kernel limits. 1912.10095 studies connecting paths and dropout stability. Vershynin supplies concentration tools. Mei et al. (10.1073/pnas.1806579115) study the mean-field training landscape. None gives a partial signed simplex bound or a finite verification of (30).
- Web queries ‘site:arxiv.org "Sharp asymptotics on the compression" Amani Bombari Mondelli ReLU conjecture’, ‘"2205.08199" simplex compression conjecture solved ETF’ and the logged author search found the posing work and unrelated records. No further arXiv ID restating the conjecture surfaced. ‘site:zenodo.org Amani Bombari ReLU frame compression conjecture simplex’ yielded unrelated records. DataCite's Bombari results besides the source address attention sensitivity and robustness.
- Web ‘site:github.com "2205.08199" Lean compression Amani’ and ‘site:github.com "ReLU compression" simplex conjecture Lean pull’ gave no resolution. GitHub Issues API is:pr "2205.08199" returned zero, as did repo:lefttosolve2/open-math-agents with "Amani" and repo:google-deepmind/formal-conjectures with "ReLU". is:pr is:open "ReLU" "simplex" Lean returned three unrelated items on dictionary recovery, ML documentation and weightspace. C11–15 inspected directly from raw TARGET.md files. Their statements address probabilistic OBDD satisfiability, zero-error NAND queries, non-B_h density, interval-polytope triangulation and group bias respectively.
- Additional GitHub query is:pr "etfOptimalityConjecture" OR "ReLU compression" OR "2205_08199" retrieved 62 items. The saved response records/github-all.json contained no occurrence of the formal predicate, underscored ID, Amani, Bombari, equiangular or regular simplex.
