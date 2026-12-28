# What a counterexample to Erdős 64 must contain

Working argument, 27 December 2026. This is a partial result. The graph proof below combines written arguments with exact finite inequalities. The accompanying Lean files cover the finite certificate, the scalar telescoping step, the propagation lemma and the survival lemma. They do not formalize all the arguments below.

## 1. Claim

Let $G$ be a finite nonempty simple undirected graph with minimum degree at least three. If it has no simple cycle of length $2^e$ for any $e\ge2$, then at least one of the following holds.

1. There is an even cycle of length at most 30.
2. There is an odd cycle of length at most 21.
3. For some $k\in\{23,25,27\}$ there is an edge lying on more than $2^{k-23}$ distinct simple $k$-cycles.

In particular every counterexample has girth at most 30. At girth at least 25 the possibilities reduce to a cycle of length 26, 28 or 30, at least five 25-cycles on an edge, or at least seventeen 27-cycles on an edge. At girth at least 29 a 30-cycle is necessary.

Here is the stronger statement we prove. Suppose none of conditions 1–3 holds. Either some length in $\{32,64,128,256,512,1024,2048\}$ occurs, or for some $i\ge0$ every even length in
$$
          [60000\cdot16^i,\ 65536\cdot16^i]
$$
occurs. The upper endpoint is itself a power of two. There is no disjointness claim.

We use the weighted nonbacktracking walk framework of [Sophie Van Outryve and Evin](https://github.com/Neverbornex/erdos64-cycle-lengths/tree/ac503569af883b49de8f28cb9f7a6839b3316286/high-girth). The new part is the short-length argument, particularly the signed combinations in Sections 3 and 4, and a choice of rates and intervals for the continuation. Section 7 specifies the two imported implications. The local obstruction at the beginning of this section does not follow merely by plugging a smaller girth into their girth-53 theorem.

Assume without loss of generality that none of 1–3 holds and that the seven listed lengths are absent. We prove the interval assertion. In the estimates we need only girth at least 17, no even cycle through length 32 and the local bounds on odd cycles explained below.

## 2. Weighted walks

Work on the Euclidean space indexed by oriented edges. Use column vectors. Let $J$ reverse edges. On the edges entering vertex $u$ let $B$ have zero diagonal and all off-diagonal entries $1/(\deg u-1)$, with no entries between different blocks. Thus $P=JB$ advances a walk one step without immediate reversal. Both $J$ and $B$ are symmetric, $J^2=I$, and $P^\top J=JP$. Each block of $B$ has eigenvalues $1$ and $-1/(\deg u-1)$. Consequently $\|P\|\le1$ and $2B^2\preceq I+B$ in the positive semidefinite order.

For any vector $x$, define
$$
 X_i=P^i x,\qquad f_k(x)=\langle x,JP^{k-1}x\rangle
       =\langle X_p,JX_q\rangle\quad(p+q=k-1),\qquad F_i(x)=f_{2i}(x).
$$
For the column and return bounds take $x$ to be a nonnegative unit vector supported on the edges **leaving one vertex** $v$. Maximize over all such vectors and roots to define $C_i=\max\|X_i\|$ and $R_k=\max f_k(x)$. The compression of $JP^{k-1}$ to this block is the return matrix at $v$. An entry sums walks with the specified first edge and reversed last edge, each weighted by the product of $1/(\deg u-1)$ over the internal visits. The matrix is symmetric and entrywise nonnegative. Its operator norm is the maximum of the quadratic form on nonnegative unit vectors, by taking absolute values. The same description with only simple cycles defines $S_k$, with $S_1=S_2=0$. In particular $S_k\le R_k$ and
$$
 R_k\le C_p C_q,\qquad
 2\|X_i\|^2\le \|X_{i-1}\|^2+F_i(x). \tag{1}
$$
The second inequality is valid also for arbitrary signed $x$ since $F_i(x)=\langle X_{i-1},B X_{i-1}\rangle$.

A closed nonbacktracking walk may retrace the first edge in its last step. Remove such terminal pairs as long as possible. A nonempty closed nonbacktracking walk cannot shrink to nothing, since that would require an immediate reversal. In a cyclically nonbacktracking closed walk with a repeated vertex, cutting at a repetition gives two closed walks without internal immediate reversals, each of length at least the girth. Therefore every even return of length at most 32 vanishes, and all returns shorter than 17 vanish. In particular $C_i^2\le2^{-i}$ for $0\le i\le16$.

At a fixed root, the part with the same first and reversed last edge is diagonal. Given the first edge $vu$, its entry for length $k$ is bounded by $R_{k-2}/(\deg u-1)$, since the relevant part of the return matrix at $u$ is tested on a vector with $\deg u-1$ entries equal to $1/(\deg u-1)$. This gives at most $R_{k-2}/2$. For $17\le k\le27$ odd, the rest consists of simple cycles. Through each specified first edge there are at most $2^{k-23}$ such cycles, each of weight at most $2^{1-k}$. This also holds when $k<23$, since those cycles are absent. By the row sum bound $S_k\le2^{-22}$. Thus $R_k\le 2^{-22}+R_{k-2}/2\le 2^{-21}$ for these odd $k$.

There is at most one nonbacktracking path of length 16 between any fixed pair of vertices. Such paths are simple by girth. The symmetric difference of two distinct paths would be a nonempty even-degree graph with an even number of edges at most 32. Its edge decomposition into simple cycles could contain only one cycle by girth, an impossibility. Now expose any first $k-16\ge1$ steps after fixing the first edge. Each prefix admits at most one continuation back to the root and its conditional weight is at most $2^{-16}$. This proves $R_k\le2^{-16}$ for all $k\ge17$.

There is a useful refinement of (1). The vectors $X_{16},X_{14},\ldots,X_0$ have pairwise disjoint supports. Otherwise, dropping the common last oriented edge gives two paths from $v$ of distinct even lengths at most 16 ending at the same vertex. The same symmetric-difference argument applies, including length zero. For $1\le l\le8$, $l<i$, $q=2i-17\ge0$, iterate (1) and use a common $X_q$ in the inner products. This gives
$$
 \|X_i\|^2\le 2^{-l-1}C_{i-l-1}^2
       +\tfrac12\sqrt{l+1}\,2^{-8} C_q . \tag{2}
$$
Indeed the remaining sum is $\tfrac12\langle \sum_{h=0}^l 2^{-h}X_{16-2h},JX_q\rangle$. Each summand inside the first argument has norm at most $2^{-8}$.

## 3. A signed difference and interpolation

For arbitrary $x$, set $Y_i=X_i-X_{i-2}/2$ for $i\ge2$ and
$$
 H_i=F_i-F_{i-1}/2,\qquad D_i=4\|Y_i\|^2-2H_i.
$$
Apply (1) to the sequence starting at $Y_2$. The bilinear term is $F_{i+1}-F_i+F_{i-1}/4$, giving $2D_{i+1}\le D_i$. In particular
$$
 \|Y_i\|^2\le 2^{-i}D_2+H_i/2,\qquad
 F_y\ge 2^{b-y}F_b-(y-b)2^{1-y}D_2
 \quad (y\ge b\ge2). \tag{3}
$$
The latter follows by summing $2^iF_i-2^{i-1}F_{i-1}\ge-2D_2$. The integer version after clearing denominators is in the Lean target `Shift64.moments`.

Take a root test vector $x$ as in Section 2. For $m\ge17$, $1\le j\le m-2$, put $y=m-j$. Apply (3) to the **signed** vector $u=X_{2j}-t x$, $t>0$. Then
$$
 F_y(u)=F_{m+j}(x)-2t F_m(x)+t^2 F_{m-j}(x).
$$

If $j\le6$, take $b=15-2j$. The even returns through 30 vanish, so $F_b(u)=F_1(u)=F_2(u)=0$. The even-index vectors involved in $Y_2(u)$ have indices at most 14 and distinct indices give disjoint supports. The only repeated index occurs when $j=1$. In that case the two coefficients at $X_2$ are $-1/2$ and $-t$. Thus
$$
 \|Y_2(u)\|^2
 \le \tfrac12(2^{-2j}+t^2)+\mathbf 1_{j=1}\,t/4 .
$$
As $D_2(u)=4\|Y_2(u)\|^2$, put $e=2^{2-y}(m+j-15)$. Inserting the estimate in (3), rearranging and minimizing over $t>0$ gives
$$
 R_{2m}\le \sqrt{(R_{2y}+e)(R_{2(m+j)}+2^{-2j}e)}
       +\mathbf 1_{j=1}\,e/4 . \tag{4}
$$

For $j>6$ use $\|Y_2(u)\|\le 3\|u\|/2$ and $|F_i(u)|\le\|u\|^2$. Hence $D_2(u)\le12\|u\|^2$. With $b=2$ equation (3) gives $F_y(u)\ge -6y\,2^{2-y}\|u\|^2$. Since $x$ and $X_{2j}$ are nonnegative, $\|u\|^2\le C_{2j}^2+t^2$. Putting $e=6y\,2^{2-y}$ gives
$$
 R_{2m}\le \sqrt{(R_{2y}+e)(R_{2(m+j)}+C_{2j}^2 e)} . \tag{5}
$$
In both estimates the minimization is $\inf_{t>0}(A t+B/t)/2=\sqrt{AB}$. No extension of a nonnegative return bound to signed vectors is assumed.

## 4. Repetitions and a bound at length 62

When $k\ge64$ is one of the missing lengths, put
$$
 U_k=\sum_{q=17}^{k-17} q R_q R_{k-q}.
$$
Then
$$
 R_k\le R_{k-2}/2+U_k. \tag{6}
$$
Here are the details, since the factor $q$ matters. First set aside the walks that return along their initial edge, as in Section 2. The remaining walks are cyclically nonbacktracking. A walk that visits the root internally can be split there into returns of lengths $p,q$ with $p+q=k$. At root $v$ the resulting matrix is bounded entrywise, for this choice of cut time, by the product of the two return matrices with the turn matrix $B_v$ between them. This costs at most $R_pR_q$ in operator norm. The incident edges are indexed by their other endpoints.

For a remaining walk $v_0,\ldots,v_k$ the root occurs only at the ends. The walk is not simple. Choose a repeated vertex with the largest proper gap $p$, say $v_s=v_{s+p}$ with $0<s<s+p<k$. Deleting that segment leaves a nonbacktracking closed walk of length $q=k-p$. Indeed, if $v_{s-1}=v_{s+p+1}$, we would have a larger proper gap or the original walk would return along its first edge. Both $p,q$ are at least 17. There are $q-1$ internal insertion sites in the remaining walk. At one such site $u$ the old turn from incident edge $a$ to $b$, $a\ne b$, had weight $1/(\deg u-1)$. Reinsertion, allowing every possible return of length $p$, replaces this by
$$
 (B_u A_{u,p} B_u)_{ab}\le R_p/(\deg u-1)
$$
where $A_{u,p}$ is the return matrix at $u$. Indeed the row and column of $B_u$ both have Euclidean norm $1/\sqrt{\deg u-1}$. This costs at most $(q-1)R_pR_q$. The split at the root adds one more copy. Overcounting tied cuts and other extra walks is harmless by nonnegativity, proving (6).

For the next step choose a root and a single nonnegative unit vector $x$ **attaining $R_{62}$**. Then
$$
 H_{32}(x)=f_{64}(x)-\tfrac12 f_{62}(x)\le U_{64}.
$$
This is where maximization is essential. A retraced edge can lead to a return at a different root, so the estimate need not hold for each individual test vector. From Section 2, $D_2(x)\le2$ by orthogonality. By (3) we have $\|Y_{32}\|\le v=\sqrt{2^{-31}+U_{64}/2}$. For $j=62,60,\ldots,46$,
$$
 f_j(x)-\tfrac12 f_{j-2}(x)=\langle Y_{32},JX_{j-33}\rangle .
$$
Telescoping at this same vector gives
$$
 R_{62}\le 2^{-9}R_{44}+v\sum_{h=0}^8 2^{-h} C_{29-2h}. \tag{7}
$$

## 5. Why the numerical inequalities suffice

Let $D=2^{192}$ and let $c_i=\mathrm{col}(i)/D$, $r_k=\mathrm{rad}(k)/D$ be the tables in `Lean/Data.lean`. Column indices are $0,\ldots,2048$, return indices $1,\ldots,4096$. Return index zero is an unused placeholder. The tables claim $C_i\le c_i$ and $R_k\le r_k$. Each entry has one designated inequality whose right side, evaluated on the tables, is at most the proposed bound, or its square for a squared inequality. All $c_i$ are positive, $c_0=1$, and zero return entries occur only at the vanishing lengths in Section 2.

The dependencies are circular, so a separate argument is necessary. Take the smallest real $\lambda\ge1$ satisfying
$$
 C_i\le\lambda^i c_i,\qquad R_k\le\lambda^{k-1}r_k.
$$
It exists since there are finitely many bounds and the ones with exponent zero already hold. Suppose $\lambda>1$.

* Every positive-index column bound is strict. In (1) the exponents on the right are $2i-2$ and $2i-1$, both below $2i$. In (2) both exponents are again strictly smaller than $2i$.
* A return bounded by a positive constant is strict. A split with $p+q=k-1>0$ is strict by the column result.
* In (4) and (5) the exponents of the two return entries average to $2m-1$. The positive additive $e$ in the first factor has strictly smaller exponent than $2y-1$. In (5) the exponent of $C_{2j}^2$ is $4j<2(m+j)-1$. Thus the resulting bound is strict.
* In (6) the exponents are $k-3$ and $k-2$, below $k-1$. In (7) the square of $v$ scales by at most $\lambda^{62}$, hence each product in the sum scales by at most $\lambda^{31+29}$. The other term has exponent 43. Both are below 61.

Thus every constraint with positive coefficient and positive exponent is strict, contradicting minimality by decreasing $\lambda$ slightly. This proves the claimed bounds at $\lambda=1$.

## 6. Exact certificate

Set $a=0.99240$, $b=0.99881$, $c=0.99895$. All terminating decimals here are exact. Put
$$
 B(T,z)=80\sum_{j=0}^{T-1}(j+1) S_{j+1} z^{-j},\qquad
 L(T,z)=2\sum_{j=0}^{T-1} S_{j+1} z^{-j}.
$$
At $T=4096$ the certificate gives
$$
 B(T,a)\le 1,\qquad B(T,c)\le0.70,\qquad L(T,c)\le0.00041. \tag{8}
$$
The ceilings in millionths of the numerical upper estimates are respectively 950525, 635206 and 405.

The Lean proposition `Check64.Certificate` in `Lean/Checks.lean` specifies every test. The proof `Check64.validated` in `Lean/Data.lean` uses kernel reduction. On columns there are 2037 uses of (1), 11 uses of (2), and the initial value. For the returns the choices are as follows.

| Tag | Number | Bound |
| --- | ---: | --- |
| 0 | 33 | Section 2 through length 32, including placeholder 0 |
| 1 | 2 | $2^{-16}$ |
| $4096+p$ | 2042 | $C_p C_{k-1-p}$ |
| $1000+j$ | 2013 | (4) or (5) |
| 2 | 6 | (6), only $64,128,256,512,1024,2048$ |
| 3009 | 1 | (7) |

For example the test for (7) first bounds the square of $v$ by $(\mathrm{rt}(32)/D)^2$ and then multiplies the final inequality by $2^9D^2$. Square comparisons require nonnegative sides. The tests for (8) round each $r_{j+1}z^{-j}$ upwards to a multiple of $1/D$ before summing. The last return, $k=4096$, uses a split. We do not assume a missing cycle there.

`Walk/confirm.py` constructs the table of returns by exact integer operations from `columns.dat`. `Walk/emit.py` finds the individual inequalities that verify the final table simultaneously and regenerates the Lean source. The history of the numerical search plays no role in the implication in Section 5.

## 7. From the finite certificate to an arbitrary order

Here are the two inputs from the [pinned high-girth source](https://github.com/Neverbornex/erdos64-cycle-lengths/blob/ac503569af883b49de8f28cb9f7a6839b3316286/high-girth/GirthExistence.lean), expressed in the present notation. For each use we take rational upper bounds on $S_k$ in the sums $B,L$. They can be cleared to a common denominator on any finite range. In the source, choose a vertex list without repetitions, the usual neighbor lists and a common multiple of $\deg u-1$ for the scale of `Frame`. Then `Path.simpleRet` counts the same weighted simple returns after rescaling. `Bound` tests the operator inequality on nonnegative integer vectors. For a nonnegative matrix this agrees with the Euclidean bound by homogeneity, density and taking absolute values. Thus `Path.simpleRadius` represents precisely the radii needed here.

1. **Propagation.** Let $0.981\le\alpha\le\beta\le1$, $\beta\ge0.986$, both rational. Let $T>0$ be even and $q>2T$ an absent even length. If $B(T,\alpha)\le1$ and an integer $m$ satisfies $16q^2\le m$ and $4m\alpha^T\le\beta^T$, then
$$
 S_{j+1}\le\beta^j/m\qquad(T\le j<q).
$$
This is `Walk64.jump` in `Lean/Shift.lean`, using `Micro.early`, `Low.propagate` and `next_band`. The short-sum hypothesis is `Low.Short`.
2. **Survival.** If $n$ is the order of the graph, then $L(n,\rho)\le1-\rho$ for rational $0<\rho<1$ is impossible. This is `StageZero.Survival.no_small_cycles`. Its proof lower-bounds the mass of simple paths under extension. A first repetition removes a simple cycle, and the sum bound would keep positive mass up to length $n$.

Assume for contradiction that for each $i\ge0$ an even length $q_i$ is missing in $[T_i,K_i]$, where $T_i=60000\cdot16^i$ and $K_i=K16^i$, $K=65536$. Use propagation first with $T=4096$, $\alpha=a$, $\beta=b$, $q=q_0$, $m=M=2^{36}=16K^2$. The needed inequality $4Ma^{4096}\le b^{4096}$ holds by direct integer comparison. Thus the range $4096\le j<T_0$ costs at most $b^j/M$ per radius.

For later steps set
$$
 \alpha_0=c,\qquad \alpha_{i+1}=\alpha_i+\frac{35+7i}{T_i},\qquad
 m_i=2^{48+10i}.
$$
The limiting rate is
$$
 \alpha_\infty=c+\frac{35\cdot16/15+7\cdot16/225}{60000}<0.99959.
$$
At step $i$, use $T=T_i$, $q=q_{i+1}$, $\alpha=\alpha_i$, $\beta=\alpha_{i+1}$, $m=m_i$. We have $2T_i<q_{i+1}$ and $16K_{i+1}^2\le m_i$. Since $\log(\beta/\alpha)\ge\beta-\alpha$ on this range and $\log 2<0.7$, the required gain follows from $35+7i\ge(50+10i)\log 2$. Thus whenever the preceding bounds meet the short-sum condition, the next block $T_i\le j<T_{i+1}$ costs at most $\alpha_{i+1}^j/m_i$ per radius.

To justify the induction put $u=b/c$. At the current rate all earlier blocks become cheaper. The initial block uses (8), the first extension uses the geometric series in $u$, and a later completed block $h$ adds at most $40T_{h+1}(T_{h+1}+1)/m_h$ to $B$ and $2T_{h+1}/m_h$ to $L$. Since $T_{h+1}\le16K\cdot16^h$, summing gives, at each cutoff $T_i$,
$$
 B(T_i,\alpha_i)\le 0.70+\frac{80}{M(1-u)^2}
        +\frac{40}{2^8}\left(1+\frac1{16K}\right)\frac43<1,
$$
$$
 L(T_i,\alpha_i)\le 0.00041+\frac{2}{M(1-u)}
      +\frac{2\cdot16K}{2^{48}}\frac{64}{63}<1-\alpha_\infty .
$$
The final strict comparisons are checked with fractions in `Walk/confirm.py`. This proves the induction. Take $i$ with $T_i\ge n$. The second bound contradicts survival at $\rho=\alpha_i$, proving the interval assertion and therefore the obstruction in Section 1.

## 8. Scope of verification

The fresh kernel replay checks the named propositions in `Lean/replay.log`. They include the scalar argument under its explicit premise, the finite arithmetic, propagation and survival. The derivation from graph walks, the simultaneous comparison, the interpretation of the finite data and the infinite sequence of bounds are written mathematics. There is no end-to-end Lean theorem for Section 1 in this package. The proof leaves open graphs with the listed short-cycle obstructions. It provides neither a counterexample nor a proof of the unrestricted conjecture.
