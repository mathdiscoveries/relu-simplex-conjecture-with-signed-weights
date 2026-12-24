# The ReLU compression conjecture with a budget on positive weights

## Source

Mohammad Hossein Amani, Simone Bombari, Marco Mondelli, Rattana Pukdee and Stefano Rini, [*Sharp asymptotics on the compression of two-layer neural networks*, arXiv:2205.08199v4, §V, p. 5](https://arxiv.org/pdf/2205.08199v4#page=5). The following quotation preserves the wording and equation numbers of the PDF.

> We conjecture that the limit objective (30) is maximized when the weights of $\mathbf V$ form an ETF, i.e., $v_i^\intercal v_j=-1/(M-1)$ for all $i\ne j$. More precisely, we conjecture that *any* ETF achieves the maximum in (30): optimizing the orientation of the ETF results in a reduction of the compression loss bounded as in (21) – with high probability.

Here ETF means a centered regular simplex. We use the ReLU kernel of (4a), (8) and (9), with the factorial $(2k)!$ in (9). The $k!$ after (22) is a typo. We distinguish the unconstrained optimizers in (6) and (28) from optimization under (A-b).

## 1. Sharp bound by the number of positive atoms

Let $d\ge1$ be an integer. Use the unit sphere $S^{d-1}\subset\mathbb R^d$, $X\sim N(0,I_d)$, $\phi_v(X)=\max(v^\top X,0)$, and
$$
g(u^\top v)=\mathbb E_X\phi_u(X)\phi_v(X),\qquad
g(t)=\frac{\sqrt{1-t^2}+t(\pi-\arccos t)}{2\pi}.
$$
Put $E_1=g(1)=1/2$. For integers $p\ge2$ set
$$
s_p=-1/(p-1),\qquad E_p=\frac{g(1)+(p-1)g(s_p)}p .
$$
A $p$-simplex $U$ consists of $p$ unit vectors with mutual inner products $s_p$ at distinct indices. Write $\omega_U=p^{-1}\sum_{u\in U}\delta_u$ for its uniform probability measure, with $\delta_u$ unit mass at $u$.

**Theorem 1.** For every integer $p\ge1$, let $\nu$ be any finite real signed Borel measure on the sphere of total mass one whose positive part in the Jordan decomposition is supported on at most $p$ points. Its negative part is arbitrary, including diffuse measures. Then
$$
Q(\nu):=\iint g(u^\top v)\,d\nu(u)\,d\nu(v)
=\mathbb E_X\left(\int\phi_v(X)\,d\nu(v)\right)^2\ge E_p .
$$
The complete list giving equality is

* for $p=1$, a unit point mass,
* for $p=2$, the uniform measure on an antipodal pair,
* for $p\ge3$, precisely
$$
\nu=(1+\tau)\omega_U-\tau\omega_{-U},\qquad \tau\ge0,
$$
where $U$ is a $p$-simplex and $-U=\{-u:u\in U\}$.

The bound is attained exactly in dimensions $d\ge p-1$ within $d\ge1$. The constants $E_p$ decrease strictly. In particular any real weights summing to one with at most $p$ positive entries satisfy the bound regardless of the length of the list. Equality is tested on the measure after adding weights at identical directions.

## 2. The published objective and limit loss

Let $M\ge2$ be an integer, $V=(v_1,\ldots,v_M)$ any ordered list of unit vectors, $G_{ij}=g(v_i^\top v_j)$, $G^+$ the Moore–Penrose inverse, and $\mathbf1$ the vector of ones.

**Corollary 2.** In every dimension, including for singular $G$,
$$
\widetilde R(V)=\mathbf1^\top G^+\mathbf1
=\left(\min_{\mathbf1^\top x=1}x^\top Gx\right)^{-1}\le E_M^{-1}.
$$
Equality holds precisely on $M$-simplices, with unique minimizing $x=\mathbf1/M$. For $d\ge M-1$ this gives the maximum (31) at every orientation. For $d<M-1$ the inequality is strict for every list.

Write $c=1/(2\pi)$, $z=M^{-1}\sum_i b_i$ and define the limit loss (10) for real $C_W$ and $\mu_a\ne0$ by
$$
\widetilde L(V,b)=C_W-2c\mu_a z+M^{-2}b^\top G b .
$$
For $1\le p\le M$, require at most $p$ indices with $\mu_a b_i>0$ and $|b_i|\le B$, where $0\le B\le\infty$ and infinity removes the box. Define
$$
z_p=\operatorname{clip}_{[-pB/M,pB/M]}(c\mu_a/E_p)
$$
using nearest-point clipping. If $d\ge p-1$, the joint minimum over $V,b$ is
$$
C_W-2c\mu_a z_p+E_p z_p^2.
$$
For $B>0$ the minimizers are exactly the feasible pairs with $z=z_p$ whose measure $\sum_i b_i\delta_{v_i}/(Mz)$ is on the equality list in Theorem 1. For $B=0$ all directions tie. In particular for $p=M$ and $B>0$ exactly the simplices with $b=z_M\mathbf1$ minimize the limit loss.

## 3. Orientation and comparison with finite targets

Assume $2\le M<N$ are integers and $d\ge M-1$. Let $w_n$ be i.i.d. mean-zero unit vectors with
$$
\sup_{\|u\|=1}\inf\{q>0:\mathbb E\exp((u^\top w_n)^2/q^2)\le2\}\le\sigma_W/\sqrt d .
$$
Let $a_n$ be i.i.d., independent of the vectors, with $|a_n|\le A$ almost surely and mean $\mu_a\ne0$, where $A,\sigma_W>0$. With independent Gaussian input as above put
$$
f_W=N^{-1}\sum_n a_n\phi_{w_n},\quad
f_{V,b}=M^{-1}\sum_i b_i\phi_{v_i},\quad
C_W=\mathbb E_X f_W^2,\quad L(V,b)=\mathbb E_X(f_W-f_{V,b})^2 .
$$

**Theorem 3.** For each $t>0$, with probability at least $1-3e^{-t^2/2}-e^{-d}$, the following hold simultaneously, with a universal numerical constant $C$.

1. For all $M$-simplices $U,U'$, all finite $B\ge0$ and the same $b\in[-B,B]^M$,
$$
|L(U,b)-L(U',b)|\le C AB\left(\frac{\sigma_W^2}d+\frac{t(1+\sigma_W)}{\sqrt N}\right).
$$
The same bound holds for the absolute difference of minima over that same box. This gives the orientation clause at the scale and confidence of (21).

2. For all $M$-simplices $U$ and $0\le B\le\infty$, use $z_M$ from Corollary 2 with this $B$. Let $\mathcal V$ be **all** ordered $M$-tuples of directions if $M\ge3$, and all ordered antipodal pairs if $M=2$. Then
$$
0\le L(U,z_M\mathbf1)-\inf_{V\in\mathcal V,\ |b_i|\le B} L(V,b)
\le C A^2\left[\sigma_W^2\left(\frac1d+\frac1N\right)+\frac{t^2}{N}\right].
$$
This includes reoptimization over unrestricted real coefficients when $B=\infty$.

3. For $M=2$ the estimate in part 2 extends to **all** ordered pairs, with the additional term $C A^2(t/\sqrt N)^{3/2}$ on the right.

**Sharpness of the rates.** There is a universal $c_*>0$ such that for every even $d\ge2M$ and $2\le M<N$ there is a target law satisfying the assumptions with $A=\mu_a=1$, $\sigma_W=4$, and a fixed reference simplex $U$ with the following properties for every $B\ge1$ (including infinity).

* The gap in part 2 is at least $c_*(1/d+1/N)$ for every realization, even if only orientation can change and the coefficients are held at $z_M\mathbf1$.
* For $M=2$, the gap allowing all pairs in part 3 is at least $c_*(1/d+N^{-3/4})$ with probability at least $1-16/d$. Thus the extra term is necessary in general, for example along even $d\ge N$ growing to infinity.

These lower bounds concern worst-case target laws and starting orientations at fixed confidence. The finite-target statements bound loss gaps and do not assert exact optimality for a realized target.
