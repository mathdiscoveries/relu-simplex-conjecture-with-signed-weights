# Correspondence with the mathematical proof

The namespace is `ReLUSimplex`. The source setup in each row is that of the
corresponding section in [the proof](proof.md). The implementation uses real
Euclidean spaces indexed by finite types. Simplex budgets p and ambient
dimensions d are positive integers. Signed measures have mass one on the unit
sphere with at most p points supporting the positive Jordan part.

## Comparison by radial differentiation

For a finite signed combination of correlations with zero total mass, let
\(F(r)=\sum_i w_i g(r t_i)\). On the open unit interval,
\[
2\pi r^2 (F(r)/r)'=\sum_i w_i(1-\sqrt{1-r^2t_i^2}).
\]
The limit of the quotient at zero is nonnegative when the first moment is
nonnegative. In `radial_comparison` a strict lower bound of
\(2\pi c r^2\) on the right then implies \(F(1)>c\).
For \(0\le z\le1\), the iteration starting at \(z/2\) and sending
\(P\) to \((z+P^2)/2\) increases to \(1-\sqrt{1-z}\).
When the signed sum is nonnegative on every positive integral power of z
and strictly positive on the square, `root_deficit_pos` proves strict
positivity on the limit by retaining one eighth of the second moment.
This supplies the test for `kernel_comparison` when \(z_i=(r t_i)^2\).

For a unit list with fewer than p positive coefficients and mass one,
the even moments are at least \(1/(p-1)\) for p ≥ 3. The simplex moments
are at most that quantity with strict inequality for degree four.
Subtracting the two simplex correlation masses gives a functional satisfying
the comparison. For p = 2 the strict comparison follows from the one-site
bound. At n = p only the nonnegative case is left, where the supporting
line argument applies.

For d < p−1 the second moment is at least \(1/(p-2)\). Remove the
simplex diagonal mass from the finite correlation sum. Its even moments
are nonnegative by the 1/p projection estimate. The first iterate applied
to the remaining sum supplies a lower bound for the square-root deficit.
The off-diagonal simplex deficit is bounded using
\(1-\sqrt{1-z}\le z\). The resulting gap is at least
\(1/(4\pi p(p-1)(p-2))\) above E_p. Here d ≥ 1 implies p ≥ 3.
As the bound is uniform it passes to signed measures by approximating the
identity on the sphere by simple functions with values on the sphere.

## Signed comparison at the full positive budget

For p ≥ 3 let m = p−1, s = −1/m and 0 < r < 1. Use the iteration above
at z = (rt)². Write D and L for the values at t = 1 and t = s at one
iteration, E = (D+mL)/p and A = r²/(2m). The feature vectors F have the
iterated kernel as their Gram matrix. The affine hull of the positive
sites has perpendicular offset w. Write R = ‖w‖² and δ(v) = R−⟨w,v⟩.
The squared norm of projection onto the direction space is at most
1−R+2δ−δ², with equality and δ = 0 at positive sites.

The supporting vector Z has squared norm at most E. Its evaluations
are nonnegative and at most q+2kδ, with value q on the positive sites.
The bounds are 0 ≤ q ≤ E, E−q ≤ 6AR/5 and A ≤ k ≤ 6A/5.
For the initial quadratic block take the direction-space projector
scaled by r/(m√2). For the added square block use
(bJ + c Z⊗Z)/√2, where J projects onto the span of the positive
features, b = (D−L)/p and c = L/E. The quadratic block stays fixed.
The next contact parameters are A(1−R)+(bD+cq²)/2 and A+cqk.
Here L ≤ 1/6 controls the slope and 2ck² ≤ A absorbs the quadratic
remainder. The norm estimate uses rank at most p for J.
Summing with signed weights and completing the square gives a deficit
of at most r²H against the simplex average, with H the squared norm of
the first moment. Thus F(r)/r + rH/5 for the kernel difference F above
is nondecreasing and has limit H/4. The full-scale difference is at
least H/20. This argument applies to finite lists before passage to
signed measures by approximation.

At equality, H vanishes and the scaled kernel averages agree throughout
the interval. Differentiate twice under the Jordan product integrals,
then differentiate the resulting family of tests with numerators
(t²)^(k+1) and denominators (√(1−(rt)²))^(2k+1). Continuity at zero
recovers each even moment. Testing against finite sums of even tensor
powers and passing to large orders bounds the sum of squared net masses
of any finite set of distinct lines by 1/p. On the positive lines the
net masses sum to at least one. Thus all p lines carry 1/p apiece and
the negative part is supported there too. The second and fourth moments
fix the squared off-diagonal correlations at s². In the vanishing first
moment, each positive coefficient is bounded by the average of the
coefficients. They must coincide, giving the common reflected mass and
the negative off-diagonal signs.

For two distinct nonantipodal positive sites take e along their difference
and f along their sum, both normalized. Let s be half the norm of their
sum. Test the signed output against |⟨e,X⟩|/2 + k⟨f,X⟩, where
k = s arccos(s)/(π√(1−s²)). The disk bound on its evaluation against a
unit feature gives a global maximum A at both sites. Twice A minus the
squared test norm exceeds 1/4 by the scalar tilt estimate. At antipodal
sites the untilted test has strict slack off their line.

## Finite targets

Write \(\alpha_n=a_n/N\), h for the sum of \(\alpha_nw_n\), and q(e) for the sum of
\(\langle e,w_n\rangle^2\). The proof in `FiniteTargets.lean` uses one event for
t ≥ 1 and the empty event for t < 1, where the required probability is negative.

*The event.* For a function of N independent samples, `bounded_mgf` integrates
one coordinate at a time and applies Hoeffding's lemma to each, which gives the
same exponential bound as the martingale argument. The assumption on the
projections gives exponential moment at most 2 at the exponent d/(4σ²) for each
vector of norm at most one, so no limit at the threshold is needed. In place of
a finite cover of the sphere, `ball_average` compares the exponential of s q(e)/4
with the average of the exponential of s q over the unit ball, at the cost of the
factor 2^d. Fubini's theorem and Markov's inequality then bound q(e) for all unit
vectors e at once. The resulting constant is 32 instead of 7 in (8).

*The even cross term.* Split the kernel as base + t/4 + remK(t). In tensor degree
k ≥ 1 project the target tensors onto the span of the M student tensors. This
bounds the squared pairing of the target and student moments by L² D min(MD,N)
times the student moment, where |α_n| ≤ L and q(e) ≤ D on unit vectors. After
completing the square, the inequality is a finite functional which is nonnegative
on all positive even powers. `remK_comparison` carries it to remK without a series.

*Absorption.* `excess` is the student energy minus E_M z², where z is the total
normalized weight. It is nonnegative and at least one sixth of the squared first
moment of the student when M ≥ 3 or the pair is antipodal. The even cross term is
absorbed by a quarter of the excess and by a small multiple of z²
(`even_absorb`). The part of z beyond the reference mean β is absorbed by the
strongly convex term E_M (z−β)². The argument thus applies to every competitor
in the box and needs no comparison of its loss with the reference.

*Arbitrary pairs.* Let r be the half-length of the sum of the two directions. The
excess is at least z² r³/6 + y²/4, where y is the length of the other component of
the first moment. With θ² = t/√N the cases r ≤ θ and r > θ replace Young's
inequality and give the additional term of order A²θ³.

## Lower bounds

The law puts independent signs divided by √k on the first k = d/2 coordinates. For
the first bound `sample_space` chooses a subspace of dimension at most M−1. It is
spanned by M−1 sample vectors if N ≤ d and by M−1 coordinate directions
otherwise. Averaging gives the required share of the sample energy, which
replaces the top eigenspace. For pairs, `length_variance` adds one vector at a
time and bounds the variance of the squared length of the sum by 2N²/k.
Chebyshev's inequality gives probability at least 1 − 8/k that the squared length
is at least N/2. The pair is then tilted with half-length N^(−1/4)/4.

## Proof ledger

| Written argument | Lean theorem that proves or replaces it |
|---|---|
| §1 Gaussian polar reduction, including endpoints | Replaced by `pair_char`, `pair_integral` using characteristic functions and `rotation_average` using Fubini. `plane_radius` computes the second moment in two dimensions. |
| §1 Angular integral and finite expansion | `arc_integral`, `ray_integral`, `gaussian_kernel`, `relu_product_integrable`, `gaussian_energy`. |
| §1 Derivatives and series | `kernel_deriv` proves the first derivative on the open interval. The second derivative and factorial expansion are replaced for the finite comparison by `rootApprox_tendsto`, `weighted_root_lower`, `root_deficit_pos`, `radial_comparison` and `kernel_comparison`. No general series formula is claimed. |
| §1 Gaussian square for signed measures | `feature_memLp`, `kernel_integrable`, `feature_product`, `signed_gaussian` work on sphere-supported measures of finite variation. |
| §1 Equation (1), tensor representation | Replaced for individual finite moments by `tensor_inner`, `outer_inner`, `weighted_norm`. The signed comparison uses finite approximants in place of an infinite direct sum. |
| §1 Equation (2), positive-support estimate | `projection_test`, `second_moment`, `even_moment` for finite lists of mass one. `ambient_second` uses a dimension bound. The signed-measure transfer `transfer_bound` concerns ReLU energy, not individual tensor norms. |
| §1 One positive atom | Replaced by the Gaussian square test `feature_test`, strict kernel monotonicity and `supported_point` in `one_signed_bound`. |
| §2 Moment densities, shift, square-root closure by resolvents and the spectral measure, positivity and iteration (3) | Replaced by radial differentiation in `radial_interval`, the scalar iteration `rootApprox_tendsto` and the finite feature construction `iter_support`. No spectral representation is needed. |
| §3 Affine span and feature construction, recursive test (4)–(5), contraction, derivative estimates and concavity | Replaced by `projection_remainder`, `affine_data`, `iter_bounds`, `test_projector`, `next_norm`, `Contact.step` and `iter_support`. |
| §3 Tangent majorant, perpendicular slack (6), completion of squares and limit | Replaced by `Contact.major`, `signed_support_sum`, `Contact.finish`, `signed_root`, `scaled_finite` and `positive_weights`. The perpendicular error is absorbed by the first moment. |
| §4 Strict definiteness on lines and collapse to positive line masses | Replaced by `corr_limit`, `scaled_eq`, `TestDeriv.transfer`, `first_scale`, `second_scale`, `next_scale`, `recover_even`, `tensor_test`, `line_mass_limit`, `lines_sq`, `mass_rigid` and `lines_support`. |
| §4 Trace bound, strict convex tangent on squared correlations, tight frame and null vector rigidity | Replaced by `line_split`, `reflected_corr`, `reflected_center`, `offdiag_rigid`, `oriented_rigid`, `equality_large` and `signed_bound`. |
| §4 Converse for reflected mixtures | Replaced by `Simplex.centered`, `kernel_reflect`, `reflection_integral`, `reflected_sum`, `Extremal.energy_eq`. |
| §5 Antipodal positive pair, off-line strictness and large-angle augmented projection | `antipodal_cap`, `probe_bound`, `supported_pair` and `antipodal_bound` handle antipodes. The large-angle projection is replaced by the same tilted test as for small angles. |
| §5 Small-angle differentiation in Gaussian space, norm gap (7), radial maximum and boundary trigonometry | Replaced by `cap_deriv`, `tilt_deriv_pos`, `tilt_lt`, `tilt_gap`, `cap_support`, `cap_boundary`, `cap_disk`, `disk_support`, `probe_norm`, `probe_measure`, `probe_bound`, `pair_coordinates`, `pair_strict` and `two_signed_bound`. |
| §6 Strict decrease and unused budget | Replaced by `kernel_secant`, `kernel_support_strict`, `simplexEnergy_affine`, `strict_decrease`, `simplex_even`, `below_budget_large`, `below_budget` for lists. |
| §6 Feasibility and orientation | Replaced by `Simplex.dimension`, `embed_euclidean`, `simplex_exists`, `simplex_iff_dimension`. `Simplex.congruent` gives an orthogonal map relating two realizations. `frame_objective` tests the Gram entries at every orientation. |
| §6 Attainment among measures | `simplex_attains` gives the witness. Replaced rigidity for the reverse direction by `margin_algebra`, `dimension_margin`, `simple_list`, `transfer_bound` and `attainment`. |
| §6 Atomic measures and repetitions | `atoms_split`, `signedIntegral_sub`, `atoms_integral`, `atoms_admissible`, `atoms_energy` account for net weights. `list_equality` applies the signed result. |
| §6 Pseudoinverse and range | `penrose_diagonal`, `Penrose.transport`, `Penrose.unique`, `penrose_existsUnique`. Replaced the constant-mode lower bound by `mass_zero` from `full_slots`, followed by `gram_solve`. |
| §6 Minimum of the quadratic form, uniqueness on simplices and (30) | `normal_minimum` uses `energy_nonneg` and completes the square. `full_slots` and `Simplex.uniform_energy` give the equality test in `frame_objective`. |
| §6 Zero box, scalar projection, construction and minimizers | `clipped_radius`, `clipped_ne_zero`, `clipped_quadratic`, `extend_list`, `clipped_value_attained`. `full_energy`, `mean_in_box`, `clipped_full` prove the optimization at p = M. For all budgets use `aligned_mean`, `aligned_energy` and `clipped_optimum`. The strict improvement at positive radius follows from the scalar projection estimate at zero. |
| §6 Minimum-norm unconstrained coefficients at fixed directions | `min_norm` completes the square. `limit_min_norm` treats the limit loss (10). `score_range` puts the target correlations in the range of the Gram matrix, and `realized_min_norm` treats the realized loss (5). |
| §7 Restriction to t ≥ 1 | Proved inside `finite_targets`, with the empty event for t < 1. |
| §7 Bounded differences, both exponential bounds | `hoeffding_one`, `bounded_mgf`, `bounded_tail`. Integration of one coordinate at a time replaces the martingale. The bound on the logarithm of the exponential moment is the same. |
| §7 Mean of the target weights, first bound in (8) | `weight_tail`, stated for the sum of the weights. |
| §7 Second moment and tail of h_W, second bound in (8) | `sum_sq_eq`, `norm_mean_le`, `norm_tail`, for fixed weights bounded by A. `section_bound` integrates over the weights. |
| §7 Projection exponential moments and the bound for a fixed unit vector | Replaced by `DirectionLaw.exp_le` and `DirectionLaw.sample_exp`, which use the exponent d/(4σ²) and bound the exponential moment by 2 for one vector and by 2^N for the sample. |
| §7 Covering of the sphere by 9^d points and the operator bound, third bound in (8) | Replaced by `parallel_sum`, `ball_average` and `DirectionLaw.second_tail`. The failure probability is again at most e^(−d). `event_scales` gives a δ with δ ≤ 1 and δ ≤ 32σ²(1/d+1/N) in place of the constant 7. |
| §7 Simultaneous event (8) | `good_event`. |
| §7 Bound on the even kernel and correlation perturbation | `remK_range` gives t²/16 ≤ remK(t) ≤ t²/8, with 1/8 in place of the constant D. `score_split` and `evenScore_bound` give the perturbation of each correlation. |
| §7 Orientation comparison, box minima and part 1 | `simplex_same_energy`, `orientation_diff`, `box_minimum`, `min_diff`, `finite_targets`. `event_scales` contains the clipped bound δ ≤ 32σ²/d + 6σ/√N. |
| §7 Confidence printed in (21) | `source_confidence`. |
| §7 Energy decomposition, S_V and coercivity (9) | `energy_split`, `excess_nonneg`, `even_lower`, `slope_large`, `centroid_bound_large` for M ≥ 3, `pair_data` and `centroid_bound_two` for antipodal pairs, combined in `centroid_bound`. The constant is 1/6 as in (9). |
| §7 Operator bound in each tensor degree | `tensor_operator` for degrees k ≥ 1, stated without the weights. |
| §7 Nuclear norm bound, singular vectors and the cross estimate (10) | Replaced by `span_energy`, `projected_cross`, `moment_cross`, `remK_comparison`, `even_cross`, `evenQ_le` and `even_absorb`. The last theorem bounds twice the cross term from above by 8A²δ + S_V/4 + z²δ/32 for 0 < δ. This one-sided bound is what the loss comparison uses. |
| §7 Bound on z from comparison with the reference loss | Not needed. `gap_core` holds for every competitor in the box and absorbs z−β using the quadratic term. |
| §7 Reference values and loss expansion | `clipped_abs`, `reference_feasible`, `Simplex.scaled_energy`, `Simplex.centered`, `loss_form`. In place of \|β\| ≤ A Lean proves \|β\| ≤ \|μ\|, and \|μ\| ≤ A holds under the assumptions. |
| §7 Loss gap and unrestricted infimum, part 2 | `gap_core`, `gap_bound` with explicit constants, `best_gap` for the infimum, `finite_targets`. |
| §8 Pair decomposition and formula for S_V | `pair_data`. |
| §8 Cubic and chord bounds | `kernel_cubic` with the written constants and `kernel_chord`. |
| §8 First moment bound and absorption with the three-halves power, part 3 | Replaced by `pair_centroid` and `pair_gap_bound`, which split at half-length θ = (t/√N)^(1/2) instead of using Young's inequality. |
| §8 Sign law, centering and unit norm | `signLaw`, `signLaw_univ`, `signLaw_support`, `signVec_norm`, `signLaw_mean`. |
| §8 Exponential bound and σ_W = 4 | `sign_exp`, `gaussian_eighth`, `signLaw_direction`. The Gaussian average is bounded by 2, as the assumption requires. |
| §8 Reference simplex and its correlations | `high_simplex`, `sign_orthogonal`, `kernel_zero`, `uniform_loss`. |
| §8 Range of β | Replaced by `sharp_beta`, which gives 1/4 ≤ β ≤ 1 for every radius at least one. The written lower end 2c = 1/π is slightly larger, and 1/4 suffices for the constant 1/200. |
| §8 Covariance eigenspace and orientation gain | Replaced by `subset_average`, `sample_space`, `Simplex.tight`, `prescribed_span`, `good_orientation`, `kernel_sum_lb` and `rotated_gain`. The minimum of N and k is replaced by the minimum of N and d, and the coefficient a = 1/(4π) by 1/16. |
| §8 Mean and variance of the squared length, Chebyshev event | `sum_sq_eq` with `signLaw_unit` and `signLaw_mean`, `sign_second`, `length_variance`, `length_tail`, for the sum without division by N. |
| §8 Tilted pair and its gain | `bend_pair`, `bend_scale`, `pair_energy`, `bend_gain`. |
| §8 Combination with constant 1/200 | `rotated_gain`, `bend_gain`, `sharp_rates`. |
| Statement after Theorem 3, necessity of the extra term | `extra_term`. |
