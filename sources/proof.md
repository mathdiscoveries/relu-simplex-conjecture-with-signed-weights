# Proof of the positive-atom bound and the compression conjecture

Use the notation of the statements in §1–3 of `target.md`. All source equation numbers refer to [Amani, Bombari, Mondelli, Pukdee and Rini, arXiv:2205.08199v4](https://arxiv.org/pdf/2205.08199v4).

## 1. Kernel and strategy

For angle $\theta=\arccos t$ the two Gaussian projections have the law of $R\cos u,R\cos(u-\theta)$ for uniform angle $u$ independent of the planar Gaussian radius $R$, with $\mathbb E R^2=2$. This includes the collinear cases by continuity. The integral of $\cos u\cos(u-\theta)/\pi$ from $\theta-\pi/2$ to $\pi/2$ gives $g(t)$ in the statement. Thus
$$
g'(t)=\frac{\pi-\arccos t}{2\pi},\qquad
g''(t)=\frac{1}{2\pi\sqrt{1-t^2}}\quad(-1<t<1).
$$
Expanding the second derivative and integrating twice yields
$$
g(t)=c+\ell t+K_1(t),\quad \ell=1/4,\quad K_1(t)=\sum_{k\ge1} A_k t^{2k},\quad
A_k=\frac{\binom{2k-2}{k-1}4^{1-k}}{2\pi(2k-1)(2k)}.
$$
The series converges uniformly through the endpoints by comparison to $\sum k^{-2}$. Put
$$
a=A_1=1/(4\pi),\quad D=\sum_k A_k=1/4-c,\quad \rho=D-a.
$$
For a signed measure as in Theorem 1 write $h=\int v\,d\nu(v)$. The energy is
$$
Q=c+\ell\|h\|^2+\sum_{k\ge1}A_k\|T_k\|_F^2,\qquad
T_k=\int v^{\otimes k}(v^{\otimes k})^\top\,d\nu(v). \tag{1}
$$
Indeed tensor inner products give powers of $u^\top v$. Here and below bounded continuous feature vectors admit Hilbert space integrals against finite signed measures. The identity with the Gaussian square follows by Fubini using $|\phi_v(X)|\le\|X\|$.

We first take $p$ to be the **actual** number of distinct positive atoms $u_i$. For the orthogonal projector $P$ onto the span of $u_i^{\otimes k}$,
$$
\langle P,T_k\rangle_F=\int \|Pv^{\otimes k}\|^2\,d\nu(v)\ge1,
\qquad \|T_k\|_F^2\ge1/p. \tag{2}
$$
The integrand is one at the positive atoms and at most one everywhere. For $p=1$ also $u_1^\top h\ge1$, strictly if there is negative mass since it gives no mass to $u_1$. This proves the claim for one atom.

For $p\ge3$, (2) alone falls short even for the quadratic term, whose simplex value is $1/(p-1)$. We will construct a test vector whose evaluations at the positive atoms are prescribed, with an upper bound elsewhere. This direction of the inequality allows an arbitrary negative part. The test uses the affine span of only the positive atoms. Its distance to the origin costs energy through the linear term. Two atoms require a separate test in §5.

## 2. A sequence of square decompositions

We need even kernels
$$
K_j(t)=t^2 f_j(t^2)=a_j t^2+K_{j+1}(t)^2,\qquad a_j=f_j(0), \tag{3}
$$
with strictly positive summable coefficients in every even degree starting at two. In particular $a_1=a$. We give the details of the closure needed here.

Consider functions $f(x)=\int_{[0,1]}(1-sx)^{-1}\,d\gamma(s)$ on $0\le x<1$, where $\gamma$ is finite positive and $f(1)<\infty$ by monotone limit. Their Taylor coefficients are the moments of $\gamma$. The function $f_1$ has this form. In fact $A_{n+1}$ is $1/(2\pi)$ times the product of the $n$th moments of the probability density $1/(\pi\sqrt{s(1-s)})$, the density $1/(2\sqrt{s})$, and the measure $ds/2$ on $[0,1]$. For the first density substitute $s=\sin^2 u$ and integrate by parts to obtain $4^{-n}\binom{2n}n$. Take the product measure and push forward by multiplication.

The operation $(f(x)-f(0))/x$ replaces $d\gamma$ by $s\,d\gamma$. Square root also preserves the class. Here is an operator proof. Work on $L^2(\gamma)$ with $S$ multiplication by $s$ and $e$ the constant one. If $\gamma=0$ the assertion is immediate. For $r>0$ put $B_r=I+ee^*/r$. Direct multiplication by $B_r-xS$ gives
$$
\frac{f(x)}{r+f(x)}=\frac1r\langle e,(B_r-xS)^{-1}e\rangle
=\frac1r\langle B_r^{-1/2}e,(I-xB_r^{-1/2}SB_r^{-1/2})^{-1}B_r^{-1/2}e\rangle.
$$
The operator in the resolvent, $B_r^{-1/2}SB_r^{-1/2}$, lies between zero and $I$. Its spectral measure at $B_r^{-1/2}e$, divided by $r$, represents this function on $[0,1]$. Integrate the measures with weight $dr/(\pi\sqrt r)$. To see that this is well defined, their integrals of continuous functions depend continuously on $r>0$ by polynomial approximation and norm continuity. The integrated positive functional has finite mass $\sqrt{f(0)}$ by
$$
\frac1\pi\int_0^\infty \frac{y}{r+y}\frac{dr}{\sqrt r}=\sqrt y\qquad(y\ge0),
$$
obtained by $r=yu^2$ for $y>0$. Hence it defines a finite positive measure by the representation theorem for positive functionals on $C[0,1]$. Applying the same identity at $y=f(x)$ proves the representation of $\sqrt f$, also finite at one.

Now set $f_{j+1}=\sqrt{(f_j-f_j(0))/x}$, with the continuous value at zero. The initial measure has mass away from zero. Shifting its moments keeps this property, and taking a square root of a strictly increasing function keeps it strictly increasing. Thus at each step the representing measure has mass away from zero and all moments are positive. This proves (3). Also $K_{j+1}(1)^2=K_j(1)-a_j$ gives $K_j(1)\le1$ by induction.

## 3. Test vectors for $p\ge3$

Set $m=p-1\ge2$, $s=-1/m$, and $e_j=(K_j(1)+mK_j(s))/p$. Let $H$ be the linear span of $u_i-u_1$, $P_H$ its projector, $w=(I-P_H)u_1$ and $r=\|w\|$. Each positive atom has the same perpendicular component $w$. Write $y(v)=\|P_Hv\|^2$, so $y(u_i)=1-r^2$ and $\dim H\le m$.

Fix depth $n\ge1$. Take a feature map $F_{n+1}$ for $K_{n+1}$ from its tensor series (the degree $2k$ block is $v^{\otimes 2k}$ times the square root of its coefficient). For $j=n,\ldots,1$ use
$$
F_j(v)=\big(\sqrt{a_j}\,vv^\top,\ F_{j+1}(v)F_{j+1}(v)^*\big)
$$
in the orthogonal sum of matrix and Hilbert–Schmidt operator spaces. By (3) its inner products are $K_j(u^\top v)$. All these maps are continuous by the kernel formula.

Starting at $Z_{n+1}=0$, $q_{n+1}=0$, we construct test vectors $Z_j$ and polynomials $q_j$ with nonnegative coefficients such that
$$
\|Z_j\|^2\le e_j,\qquad
0\le\langle Z_j,F_j(v)\rangle\le q_j(y(v)),\qquad
q_j(1)\le e_j, \tag{4}
$$
with equality in the evaluation upper bound at all $u_i$.

At step $j$, abbreviate $L=K_{j+1}$, $l=L(s)>0$, $b=(L(1)-l)/p>0$, $e=e_{j+1}=b+l$, and let $P$ project onto the span of the $p$ vectors $F_{j+1}(u_i)$. Set
$$
Z_j=\left(\frac{\sqrt{a_j}}m P_H,\ bP+\frac{l}{e} Z_{j+1}Z_{j+1}^*\right),
\qquad
q_j(y)=\frac{a_j}m y+b L(1)+\frac{l}{e} q_{j+1}(y)^2. \tag{5}
$$
The projector term evaluates to $b\|PF_{j+1}(v)\|^2\le bL(1)$ with equality at each positive atom. This and the induction hypothesis give the evaluation claims. Squaring the norm, using $\operatorname{rank}P\le p$ and $\|PZ_{j+1}\|^2\le e$, yields
$$
\|Z_j\|^2\le a_j/m+p b^2+2bl+l^2=e_j.
$$
The last identity follows by (3) and $[L(1)^2+ml^2]/p=pb^2+2bl+l^2=bL(1)+le$. Thus
$$
0\le e_j-q_j(1)=\frac{l}{e}(e^2-q_{j+1}(1)^2)\le2l(e-q_{j+1}(1)).
$$
Since $l\le L(1)/m^2\le1/4$, we have $0\le e_1-q_1(1)\le2^{-n}$. The same recursion gives
$$
q_j'(1)\le a_j/m+2l q_{j+1}'(1)\le K_j(1)/m,
$$
by downward induction using $2lL(1)\le L(1)^2$.

Write $q=q_1$. On $[0,1]$ we have $a/m\le q'\le D/m$ and
$$
(1-y)q''(y)\le q'(1)-a/m\le\rho/m.
$$
Indeed each monomial of degree $k\ge2$ uses $(k-1)(1-y)y^{k-2}\le1$ by the geometric sum. Consequently $z\mapsto q(1-\|z\|^2)$ is concave on the unit ball. Its Hessian is $-2q'I+4q''zz^\top\preceq(-2a+4\rho)I/m\prec0$ (use $3<\pi<22/7$). Its tangent at $w$ majorizes every evaluation in (4) for $z=(I-P_H)v$, with equality at the positive atoms. Putting $k_0=q'(1-r^2)$ therefore gives
$$
\left\langle Z_1,\int F_1\,d\nu\right\rangle
\ge q(1-r^2)+2k_0(r^2-w^\top h).
$$
In fact we may add on the right the nonnegative quantity
$$
J=b\int\|(I-P)F_2(v)\|^2\,d\nu^-(v) \tag{6}
$$
with $b,P$ from step one and $\nu^-$ the negative part, because this much slack was already present in (5). The value of $J$ is independent of depth. The squared distance to the span is determined solely by the kernel $K_2$, by taking the infimum of squared errors over linear combinations.

Apply $\|Y\|^2\ge2\langle Z_1,Y\rangle-\|Z_1\|^2$ to $Y=\int F_1\,d\nu$. Since $E_p=c+e_1$ and $q(1-r^2)\ge e_1-2^{-n}-Dr^2/m$, this gives
$$
Q-E_p\ge 2J-2^{1-n}+\ell\|h\|^2-4k_0 w^\top h+(4k_0-2D/m)r^2.
$$
Completing the square and using $a/m\le k_0\le D/m$ bounds the last three terms below by
$$
\ell\|h-2k_0 w/\ell\|^2+\frac{4a-2D-8D^2}{m}r^2 .
$$
The coefficient in the numerator is strictly positive, for instance $a>0.079$ and $D<0.092$. Letting $n$ tend to infinity proves the inequality. Equality requires $J=r=0$, then $h=0$ by the same estimate.

## 4. Rigidity for $p\ge3$

If $J=0$, almost every negative direction lies on a line through a positive atom. Indeed, for any list of distinct unoriented lines take unit representatives $v_i$. The Gram matrix $[K_2(v_i^\top v_j)]$ is positive definite. In a null combination, the corresponding combination of $v_i^{\otimes 2k}$ must vanish for every $k\ge1$ by strict coefficient positivity. Taking inner products with $v_j^{\otimes 2k}$ and passing to infinity kills every coefficient except the $j$th. Also $F_2(v)=F_2(-v)$ by evenness. This proves the assertion from (6).

Combine the net masses on these at most $p$ lines, since the kernel $K_1$ is even. Their representatives belong to $H$ because $r=0$. If fewer than $p$ line masses are positive, (2) for the combined list bounds the even energy below by $D/m$. This is strictly larger than $e_1$, since
$$
\frac{1+m^{1-2k}}{m+1}\le\frac1m
$$
is strict for $k\ge2$. Thus there are $p$ distinct lines with positive masses $x_i$, summing to one, represented by the original $u_i$.

The matrix $\sum x_i u_i u_i^\top$ has trace one and rank at most $m$, so $\sum x_i x_j(u_i^\top u_j)^2\ge1/m$ with equality only for $P_H/m$ and $\dim H=m$. The function $\psi(y)=\sum A_k y^k$ is strictly convex on $[0,1]$. Its tangent $A+By$ at $1/m^2$ has $B>0$ and $J_1=\psi(1)-A-B>0$. Applying the tangent off the diagonal bounds the even energy below by
$$
A+B/m+J_1\sum x_i^2\ge A+B/m+J_1/p=e_1,
$$
where the identity follows by substitution. Equality forces $x_i=1/p$ and $\sum u_i u_i^\top=(p/m)P_H$. In particular the Gram matrix of the $u_i$ is $(p/m)(I-zz^\top)$ for a unit null vector $z$ with $z_i^2=1/p$ by the diagonal.

On line $i$ the positive mass is $1/p+t_i$ at $u_i$, with $t_i\ge0$ the negative mass at $-u_i$. The condition $h=0$ puts the strictly positive vector $(1/p+2t_i)_i$ in the one-dimensional null space. Hence all $t_i$ agree and $z$ has constant sign. The Gram matrix has off-diagonal entries $-1/m$. This is the asserted family with $\tau=pt_i$. Conversely every member has zero first moment and uniform line masses, so (1) gives equality.

## 5. Two positive atoms

For an antipodal positive pair $\pm u$, every $T_k$ has inner product at least one with the rank-one projector onto $u^{\otimes k}$. This is strict for $k=1$ if there is any negative mass off the line. Hence $Q\ge c+D=1/4$, and equality requires no negative mass and $h=0$, giving the uniform pair.

For two distinct nonantipodal positive atoms choose orthonormal coordinates in their plane so that
$$
u_\pm=\pm C e_1+S e_2,\qquad C=\cos\alpha,\quad S=\sin\alpha,\quad 0<\alpha<\pi/2.
$$

**The case $\alpha\ge\pi/4$.** Write $T=\int (1,v)(1,v)^\top\,d\nu(v)$ with column vectors, and let $P$ project onto the span of $(1,u_\pm)$. Then $\langle T,P\rangle\ge2$ as in (2), $\|P\|_F^2=2$ and $P_{00}=1/(1+S^2)$ since the span is generated by $(0,e_1),(1,S e_2)$. Thus
$$
1+2\|h\|^2+\|T_1\|_F^2=\|T\|_F^2\ge2+\|T-P\|_F^2\ge2+1/9 .
$$
By (1), (2) and $\ell\ge2a$ we have $Q\ge c+a(1+1/9)+\rho/2>1/4$, using $a/9>\rho/2$.

**The case $0<\alpha<\pi/4$.** In Gaussian $L^2$ consider $F=(\phi_{u_+}+\phi_{u_-})/2$ and $F'=dF/d\alpha$. Differentiation in $L^2$ follows by dominated convergence of difference quotients, bounded by $\|X\|$ and converging off two null hyperplanes. Put $x=2\alpha$. Differentiating the kernel gives
$$
E=\|F\|^2=\tfrac14+\frac{\sin x-x\cos x}{4\pi},\quad
H_0=\langle F,F'\rangle=\frac{x\sin x}{4\pi},\quad
D_0=\|F'\|^2=\frac{\pi+\sin x+x\cos x}{4\pi}.
$$
Indeed each individual derivative has squared norm $1/2$ by reflection symmetry. The cross inner product of derivatives is the mixed derivative of $g(-\cos(\alpha+\beta))$ at $\beta=\alpha$, namely $(\sin x+x\cos x)/(2\pi)$.

Let $\lambda=H_0/D_0$ and $Z=F-\lambda F'$. Then $\lambda\le x/\pi\le1/2$ and $\lambda<\tan\alpha$. By symmetry
$$
\langle Z,\phi_{u_\pm}\rangle=\langle Z,F\rangle=\|Z\|^2=E-H_0^2/D_0>1/4. \tag{7}
$$
For strictness multiply out to obtain the equivalent inequality $\pi(\sin x-x\cos x)>x^2-\sin^2 x$. Both sides vanish at zero, and the derivative of the right side is $2(x-\sin x\cos x)\le2x\sin x<\pi x\sin x$ on $(0,\pi/2)$. Here $x(1-\sin x)\le\sin x\cos x$ follows from $x\le\tan x$.

We show that (7) is the global maximum of $\langle Z,\phi_v\rangle$. This is essential because negative mass can be placed anywhere. On the closed disk of planar projections of $v$ define $t_\pm=v^\top u_\pm$ and $j_\pm=v^\top u'_\pm$. The function
$$
H(v)=4\pi\langle Z,\phi_v\rangle
=\sum_{\pm}\big[\sqrt{1-t_\pm^2}+\arccos(-t_\pm)(t_\pm-\lambda j_\pm)\big]
$$
depends only on the projection and extends by this formula to the whole disk. At an interior point, differentiating along radial scaling of the projection at scale one gives
$$
H-\sum_\pm\left(\sqrt{1-t_\pm^2}+\lambda\frac{t_\pm j_\pm}{\sqrt{1-t_\pm^2}}\right)\ge H-2-2\lambda,
$$
since $t_\pm^2+j_\pm^2\le1$. At any candidate with $H\ge\pi$ this is positive. By (7) a maximum must be on the boundary.

Swapping the two atoms reflects the first coordinate. Also $H(v)-H(-v)=2\pi(S-\lambda C)v_2$ by the formula, with $S-\lambda C>0$. It suffices to take $v=(\cos\beta,\sin\beta)$ for $0\le\beta\le\pi/2$. Set $U=C+\lambda S$ and $W=S-\lambda C$, both positive. Substitution of $t_+=\cos(\beta-\alpha)$, $t_-=-\cos(\beta+\alpha)$ gives
$$
H=
\begin{cases}
[2S+(\pi-2\alpha)U]\cos\beta+(\pi+2\beta)W\sin\beta,&\beta\le\alpha,\\
[2C+(\pi+2\alpha)W]\sin\beta+(\pi-2\beta)U\cos\beta,&\beta\ge\alpha .
\end{cases}
$$
At $\beta=\alpha$ its derivative vanishes by $\langle Z,F'\rangle=0$ and symmetry. For $0<\beta\le\alpha$, $H'/\sin\beta$ is a constant plus $W(\pi+2\beta)\cot\beta$, strictly decreasing since $2\sin\beta\cos\beta<\pi+2\beta$. For $\alpha\le\beta<\pi/2$, $H'/\cos\beta$ is a constant minus $U(\pi-2\beta)\tan\beta$, strictly decreasing since $\sin(\pi-2\beta)<\pi-2\beta$. So $H'>0$ on $(0,\alpha)$ and $H'<0$ on $(\alpha,\pi/2)$. Since $H$ is continuous on $[0,\pi/2]$, its maximum there is at $\alpha$.

Integrating the resulting upper bound against the negative part and using equality on the positive atoms gives $\langle Z,\int\phi_v\,d\nu\rangle\ge\|Z\|^2$. Cauchy–Schwarz and (7) give $Q\ge\|Z\|^2>1/4$, completing the two-atom case.

## 6. Budgets, equality and the published objective

For $p\ge2$ the expression for $E_p$ is $c+\sum A_k(1+(p-1)^{1-2k})/p$. Each summand decreases strictly, and $E_1>E_2$. Thus the theorem for exactly $p$ positive atoms implies the version for at most $p$, with no additional equalities. For $p=1$ a simplex is a single unit vector, which exists because $d\ge1$. For $p\ge2$ a simplex Gram matrix is $p(I-\mathbf1\mathbf1^\top/p)/(p-1)$, positive semidefinite of rank $p-1$. Its spectral factorization gives precisely the asserted feasibility condition. Two lists with that Gram matrix are related by an orthogonal map since matching the columns preserves all norms of linear combinations. This completes Theorem 1.

For a finite list, $G\succeq c\mathbf1\mathbf1^\top$ by the expansion, so every null vector is orthogonal to $\mathbf1$. Hence $y=G^+\mathbf1$ satisfies $Gy=\mathbf1$ and $R=\mathbf1^\top y=y^\top Gy>0$. When $\mathbf1^\top x=1$, completing the square gives
$$
x^\top Gx=1/R+(x-y/R)^\top G(x-y/R).
$$
Apply Theorem 1 to $\sum_i x_i\delta_{v_i}$ with budget $M$. Equality needs $M$ distinct positive atoms, using every index, hence exactly the uniform simplex. Conversely it attains $E_M$. This proves the claim for (30), with no sign or nonsingularity restriction.

For the limit loss, $B=0$ is immediate. If $B>0$ a small mean $z$ of the sign of $\mu_a$ on one active neuron improves on $C_W$, whereas $\mu_a z\le0$ gives loss at least $C_W$. For $\mu_a z>0$, $|z|\le pB/M$ and $\sum b_i\delta_{v_i}/(Mz)$ has at most $p$ positive atoms. Theorem 1 gives $M^{-2}b^\top G b\ge E_p z^2$. Minimizing the resulting scalar quadratic gives $z_p$ and the stated equality test. A uniform $p$-simplex with each active coefficient $Mz_p/p$ and zeros elsewhere attains it, using one arbitrary direction when $p=1$. This proves Corollary 2.

At fixed $V$ the unconstrained minimum-norm coefficient vector for (10) is $Mc\mu_a G^+\mathbf1$, by the normal equations. For (5) it is $MG^+s$ with $s_i=\mathbb E_X f_W\phi_{v_i}$, since any null combination of features vanishes in $L^2$ and is orthogonal to $f_W$. Neither formula presupposes feasibility under a box.

## 7. Finite networks, including unrestricted regression

We establish Theorem 3 independently of the source's concentration lemmas. Let
$$
\bar a=N^{-1}\sum a_n,\quad h_W=N^{-1}\sum a_n w_n,\quad
\delta=\left\|N^{-1}\sum w_n w_n^\top\right\|_{\rm op}\le1 .
$$
It suffices to prove the assertions for $t\ge1$, as the probability lower bound is negative otherwise. We use the event
$$
|\bar a-\mu_a|\le At/\sqrt N,\qquad
\|h_W\|\le A(1+t)/\sqrt N,\qquad
\delta\le 7\sigma_W^2(1/d+1/N). \tag{8}
$$
The first failure probability is at most $2e^{-t^2/2}$ by Hoeffding's inequality. For the second, independence and centering give $\mathbb E\|h_W\|^2\le A^2/N$ and a change in one sample changes the norm by at most $2A/N$. The bounded differences inequality gives failure probability at most $e^{-t^2/2}$. For completeness, both exponential bounds follow by revealing samples successively. For a function with single-sample oscillations $c_i$, the conditional expectation martingale has centered differences supported conditionally in intervals of lengths $c_i$ by averaging over the future. Their conditional log moment generating functions have second derivative at most $c_i^2/4$ by the tilted variance bound around the interval midpoint. Integration and conditioning give log moment bound $\lambda^2\sum c_i^2/8$, hence one-sided tail $\exp(-2u^2/\sum c_i^2)$ by optimizing the exponential Markov bound. Apply with $c_i=2A/N$ and $u=At/\sqrt N$.

For any fixed unit $v$ the exponential moment assumption (by monotone limit at the threshold) and independence give
$$
\Pr\left\{N^{-1}\sum(v^\top w_n)^2>\frac{\sigma_W^2}{d}(\log 2+u/N)\right\}\le e^{-u}.
$$
A maximal $1/4$-separated set on the sphere covers it within $1/4$ and has at most $9^d$ points by comparing disjoint radius-$1/8$ balls with the radius-$9/8$ ball. The maximum quadratic form on this set is at least $\delta/2$, since moving a top unit eigenvector by at most $1/4$ changes its quadratic form by at most $2\delta/4$. Take $u=d(1+\log9)$ and a union bound to obtain the last estimate of (8) except with probability $e^{-d}$.

For every unit $v$, $0\le K_1(v^\top w)\le D(v^\top w)^2$. Thus
$$
|\mathbb E_X f_W\phi_v-c\bar a|\le\ell\|h_W\|+DA\delta.
$$
Two simplices with the same $b$ have identical quadratic terms and means. Their loss difference is at most $4B(\ell\|h_W\|+DA\delta)$, also bounding the difference of minima over the same box by uniformity. Use (8) and $\delta\le 7\sigma_W^2/d+\sqrt7\sigma_W/\sqrt N$ from clipping at one. This proves part 1, with confidence at least $1-4e^{-t^2/16}-2e^{-d}$ and an upper bound of the form (21) since $M\ge2$.

### A bound that does not use the coefficient box

For a competitor put $x_i=b_i/M$, $z=\sum x_i$, $h_V=\sum x_i v_i$ and
$$
T_{V,k}=\sum x_i v_i^{\otimes k}(v_i^{\otimes k})^\top,\qquad
T_{W,k}=N^{-1}\sum a_n w_n^{\otimes k}(w_n^{\otimes k})^\top.
$$
Write $Y_V=(\sqrt{A_k}T_{V,k})_{k\ge1}$ and similarly $Y_W$ in the Hilbert direct sum with Frobenius norms. Set
$$
S_V=\|f_{V,b}\|_2^2-E_M z^2
=\ell\|h_V\|^2+\|Y_V\|^2-(E_M-c)z^2.
$$
Throughout the competitor class in part 2 we have
$$
S_V\ge\tfrac16\|h_V\|^2. \tag{9}
$$
For $M=2$ on an antipodal pair, $S_V=\|h_V\|^2/4$. For $M\ge3$, if $z=0$ use (1) with constant term $cz^2$. Otherwise normalize the coefficients by $z$. If any normalized coefficient is nonpositive, (2) gives $\|Y_V\|^2\ge Dz^2/(M-1)\ge(E_M-c)z^2$. For positive normalized coefficients we use the same-sign linear programming argument of [Cohn and Kumar, §4, p. 121](https://arxiv.org/pdf/math/0607446#page=23). Take the tangent $A'+B't$ to $g$ at $s_M$, with $B'=g'(s_M)\ge1/6$. Its diagonal gap $J'=g(1)-A'-B'$ is positive. Applying it off the diagonal gives
$$
\|f_{V,b}\|_2^2\ge A'z^2+B'\|h_V\|^2+J'\sum x_i^2
\ge E_M z^2+B'\|h_V\|^2,
$$
since $A'+J'/M=E_M$. This proves (9).

The next estimate controls large cancelling coefficients. Here $C_0$ denotes a universal constant which may increase between bounds.
$$
|\langle Y_W,Y_V\rangle|
\le C_0 A\big(\delta |z|+\sqrt\delta\sqrt{S_V}\big). \tag{10}
$$
Indeed $\|T_{W,k}\|_{\rm op}\le A\delta$ for every $k$. For a unit tensor $q$, the squared contraction $|\langle q,w_n^{\otimes k}\rangle|^2$ is bounded by the squared norm of contracting just its first index with $w_n$, by Cauchy–Schwarz. Averaging the latter gives at most $\delta$ by the operator bound on the sample second moment, summing over the remaining indices. Also $\|T_{W,k}\|_*$ (the sum of singular values) is at most $A$ by the triangle inequality, so $\|T_{W,k}\|_F\le A\sqrt\delta$. As $T_{V,k}$ has rank at most $M$, its sum of singular values is at most $\sqrt M\|T_{V,k}\|_F$. Expanding in singular vectors or using Frobenius Cauchy–Schwarz therefore gives
$$
|\langle Y_W,Y_V\rangle|\le A\sqrt D\min(\sqrt M\delta,\sqrt\delta)\|Y_V\|.
$$
Since $\|Y_V\|\le\sqrt{S_V}+\sqrt{2D/M}|z|$ by $E_M-c\le D/(M-1)$, using the smaller factor separately on each term proves (10).

Let $\beta=z_M$ and use the reference $U,\beta\mathbf1$. Then $|\beta|\le A$, $h_U=0$ and $S_U=0$. It suffices to compare competitors of loss at most the reference loss. For these,
$$
\sqrt c|z|\le\|f_{V,b}\|_2\le2\|f_W\|_2+\|f_{U,\beta\mathbf1}\|_2\le3A/\sqrt2.
$$
The expansion of the loss is
$$
L=C_W+E_M z^2-2c\mu_a z+S_V
-2c(\bar a-\mu_a)z-2\ell h_W^\top h_V-2\langle Y_W,Y_V\rangle .
$$
The quadratic $E_M z^2-2c\mu_a z$ increases by at least $E_M(z-\beta)^2$ from its constrained minimum at $\beta$, since $|z|\le B$. Subtract the reference expansion. The term with $(\bar a-\mu_a)(z-\beta)$ costs at most $E_M(z-\beta)^2+c^2(\bar a-\mu_a)^2/E_M$. By (9), (10) and the bound on $|z|$, the remaining cross terms in the difference are bounded in absolute value by
$$
C_0 A^2\delta+C_0(\|h_W\|+A\sqrt\delta)\sqrt{S_V}
\le S_V+C_0(\|h_W\|^2+A^2\delta).
$$
This proves the loss gap bound $C_0[(\bar a-\mu_a)^2+\|h_W\|^2+A^2\delta]$. Taking the infimum and applying (8) proves part 2, without requiring attainment in an unbounded parameter space. The inequalities are simultaneous on (8), which depends only on the target. This proves the first two assertions of Theorem 3.

## 8. The two-neuron transition and sharpness

For arbitrary pairs write $x_1=(z+q)/2$, $x_2=(z-q)/2$, $t_0=v_1^\top v_2$, $u=\sqrt{(1+t_0)/2}$ and $v=\sqrt{1-u^2}$. Here $v$ without a subscript is a scalar. The sum and difference of the directions are orthogonal. Thus
$$
\|h_V\|^2=z^2u^2+q^2v^2,\qquad
S_V=\tfrac12 z^2g(t_0)+\tfrac12 q^2(1/2-g(t_0)).
$$
We have
$$
\frac4{3\pi}u^3\le g(2u^2-1)\le\frac23 u^3,\qquad
1/2-g(t_0)\ge v^2/2 .
$$
Indeed $g'(2u^2-1)=\arcsin(u)/\pi$ and $u\le\arcsin u\le\pi u/2$, so integrate with differential $4u\,du$. The second bound uses convexity and the chord joining the endpoints. Consequently $S_V\ge 2z^2u^3/(3\pi)+q^2v^2/4$. In particular (10), which uses only $S_V\ge0$ and the energy identity, remains valid. In the loss comparison $|z|\le C_0 A$ still holds, giving
$$
\|h_V\|\le C_0(A^{1/3}S_V^{1/3}+\sqrt{S_V}).
$$
In place of (9), use this inequality in the linear cross term. Young's inequality, or maximizing $b y^{1/3}-y/2$ over $y\ge0$, bounds $C_0 A^{1/3}\|h_W\| S_V^{1/3}$ by $S_V/2+C_0 A^{1/2}\|h_W\|^{3/2}$. The terms proportional to $\sqrt{S_V}$ are absorbed by the remaining $S_V/2$ with a change in numerical constants. This adds at most $C_0 A^2(t/\sqrt N)^{3/2}$ on (8). All three parts thus use the same event.

For the lower bounds put $k=d/2\ge M$ and split the coordinates into two $k$-dimensional spaces. Take $a_n=1$ and let each $w_n$ have independent signs divided by $\sqrt k$ in the first space, zero in the second. All signs are independent and uniform on $\{-1,1\}$. These are centered unit vectors. For a unit direction the moment generating function of its projection $Z$ is bounded by $\exp(\lambda^2/(2k))$ at $\lambda$ by $\cosh r\le e^{r^2/2}$ from the power series. With an independent scalar standard Gaussian $G_0$,
$$
\mathbb E\exp(d Z^2/16)=\mathbb E\exp(\sqrt{d/8}\,G_0 Z)
\le\mathbb E\exp(G_0^2/8)<2,
$$
as required. Fix the reference simplex in the second space and put $\beta=z_M=c/E_M\in[2c,1]$. Every target correlation at its vertices equals $c$.

For every sample orient a simplex in the top $M-1$ eigenspace of the sample second moment in the first space. This matrix has trace one and rank at most $\min(k,N)$, so the sum of the top $M-1$ eigenvalues is at least $(M-1)/\min(k,N)$ by averaging (and $M-1\le\min(k,N)$). The simplex second moment is the projector onto this space divided by $M-1$ and its mean vanishes. Since $K_1(t)\ge a t^2$, the average target correlation increases by at least $a/\min(k,N)$. The student energy stays fixed. Hence the orientation gain is at least $2\beta a/\min(k,N)$, proving the first lower bound.

Finally $\mathbb E\|h_W\|^2=1/N$ and $\operatorname{Var}(\|h_W\|^2)\le 2/(kN^2)$, since in the expansion of the squared norm distinct unordered cross pairs are uncorrelated by centering and each dot product has second moment $1/k$. Chebyshev's inequality gives $\|h_W\|\ge1/\sqrt{2N}$ except with probability at most $8/k=16/d$. On that event take $M=2$, $u=N^{-1/4}/4$, and use directions
$$
u\frac{h_W}{\|h_W\|}\ \pm\ \sqrt{1-u^2}\,e
$$
with a unit $e$ in the second space. Keep both output coefficients equal to $\beta$. Relative to the reference, the gain is at least
$$
2\beta\ell u\|h_W\|-\tfrac12\beta^2g(2u^2-1)
\ge \beta N^{-3/4}\left(\frac1{8\sqrt2}-\frac1{192}\right),
$$
since the even cross term is nonnegative. The best gain is at least the maximum of this and the orientation gain, hence at least half their sum. Since $1/\min(k,N)\ge(1/d+1/N)/2$, $\beta\ge1/\pi$ and $a=1/(4\pi)$, both lower bounds hold with $c_*=1/200$. This completes Theorem 3.
