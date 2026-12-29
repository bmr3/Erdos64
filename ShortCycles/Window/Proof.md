# A logarithmic bound for power-of-two cycles at girth 31

Bruno Márquez Rivera · 28 December 2026 · AI-assisted proof formalized in Lean 4

## Statements

All graphs are finite, nonempty, simple and undirected. Write $n=|V|$, $b=1+\lfloor\log_2 n\rfloor$, and let $q$ be the smallest power of two at least $20480b$. Thus $q<40960b$. A dyadic cycle is a simple cycle of length $2^e$ with $e\ge2$. Define the degree deficit by

$$
D(H)=\sum_{u\in V(H)}(3-d_u)_+,\qquad d_u=\deg_H(u).
$$

**Theorem 1.** If $H$ has girth at least 29, has no 30-cycle and satisfies $D(H)\le n/3000$, then it has a dyadic cycle of length at most $q$. In particular this applies at girth at least 31. A forest is taken to have infinite girth.

**Corollary 2.** If the minimum degree is at least three, the girth is at least 29 and there is no 30-cycle, some single dyadic length at most $q$ occurs on more than $n/(12000q)$ edge-disjoint cycles. In particular the count exceeds $n/(491520000b)$.

**Corollary 3.** Let $G$ have minimum degree at least three. If there is no dyadic cycle of length at most $q$, then some single non-dyadic length in $\{3,\ldots,28,30\}$ occurs on more than $n/2430000$ edge-disjoint cycles. At girth at least 29, more than $n/180000$ edge-disjoint 30-cycles are necessary. In cubic graphs the cycles in each packing are also vertex-disjoint.

These are partial results on Erdős #64. The proof adapts the [high-girth work of Sophie Van Outryve and Evin](https://github.com/Neverbornex/erdos64-cycle-lengths/tree/ac503569af883b49de8f28cb9f7a6839b3316286/high-girth). We use their propagation theorem, a different initial estimate from signed walk moments, and a finite simple-path argument with a degree-dependent starting weight. [Section 7](#7-verification-boundary) links the complete Lean statements and explains their scope.

## 1. Deriving the packing statements

Deleting $s$ edges while keeping all vertices increases the deficit by at most $2s$. For Corollary 2 choose a maximal edge-disjoint packing separately at each dyadic length at most $q$. Delete the union of all edges used. Maximality at each length kills every such cycle. These packings can overlap across lengths. If $p$ is the largest of their sizes, fewer than $2qp$ edges suffice when $p>0$, by the geometric sum of the lengths. Theorem 1 forces deletion of more than $n/6000$ edges, proving the bound and ruling out $p=0$.

For Corollary 3 do the same with the non-dyadic lengths from 3 to 30 **except 29**. The remaining graph has girth at least 29, no 30-cycle and still no dyadic cycle of length at most $q$. The sum of the selected lengths is $465-3-4-8-16-29=405$, so $405p>n/6000$. At girth at least 29 only 30 can contribute. Finally two edge-disjoint cycles through a common vertex require at least four incident edges.

## 2. Initial estimates for Theorem 1

Suppose $H$ satisfies the hypotheses but has no dyadic cycle of length at most $q$. For $n\le63$ the deficit must vanish, so a breadth-first tree to depth five has at least $1+3(2^5-1)=94$ vertices, since the girth forbids collisions. Hence $b\ge7$. Put $K=65536$. Then $q>2K$.

Use weights $w_u=1/\max(2,d_u-1)$. At each root $v$, the simple return matrix at length $k$ is indexed by neighbors $a,c$ of $v$. Its entry is the sum over traversals of simple cycles starting $v,a$ and ending $c,v$ of the product of $w$ over the internal vertices. Let $S_k$ be the largest Euclidean operator norm of such a matrix over the roots, with empty matrices and lengths below three contributing zero. For a positive rational $x$ write

$$
B(T,x)=80\sum_{j<T}(j+1)S_{j+1}x^{-j},\qquad
L(T,x)=2\sum_{j<T}S_{j+1}x^{-j}
$$

with indices starting at zero. Set

$$
a=0.99232,\qquad a'=0.99873,\qquad c=0.99880,\qquad
\rho=0.999424,\qquad z=1/\rho,\qquad \epsilon=0.000204.
$$

All terminating decimals denote rationals. The bounds we use are

$$
 B(4096,a)\le1,\quad B(4096,c)\le0.64,\quad L(4096,c)\le0.000407.
 \tag{1}
$$

For clarity, here are the exact inputs to (1).

* Use Appendix A of the [paper](../../Manuscript/Girth31.pdf). It incorporates the small-degree modifications and explains the length-62 inequality without assuming that a maximizing probe exists. Up to length 32 every even return vanishes, since a non-simple cyclically nonbacktracking walk needs at least twice the girth and a simple 32-cycle is excluded. Odd lengths through 27 are absent. These give all the initial estimates there, including uniqueness for 16-edge paths. The missing lengths used at the later collision steps are $64,128,256,512,1024,2048$. No assumption at a larger length is needed for this table.
* The preceding argument bounds $S_k$ by the entries `Check64.rad k / Check64.D` for $1\le k\le4096$. Use the **Walk** table only. The [original table checks](../Lean/Checks.lean) and `Check64.validated` certify its numerical inequalities. Here `Check64.D` is $2^{192}$, unrelated to the graph deficit.
* The [additional rate table](../Lean/WindowData.lean) uses these identical return entries. The theorem `Check64.opening` proves the three upper comparisons for the table after rounding upwards and also the initial gain below. The ceilings in millionths are $997481,639105,407$. No use is made of a change of rate without recalculating its cost.

## 3. Propagation and the terminal path estimate

We record the exact form of the imported implication. Suppose $T=2r>0$, $Q=2N>2T$ is an absent length, $0.981\le\alpha\le\beta\le1$, $\beta\ge0.986$, and $m$ is a positive integer. Take both rates rational. Assume a rational upper table witnessing $B(T,\alpha)\le1$, with

$$
 16Q^2\le m,\qquad 4m\alpha^T\le\beta^T.
$$

Then for $T\le j<Q$ we have $S_{j+1}\le\beta^j/m$. In addition, for each $u$ form the vector $P_u$ indexed by starting oriented edges. Its component sums the products of internal weights of all **simple paths of length $N+1$** starting with that edge and ending at $u$. Then

$$
 \|P_u\|_2 \le 2(\alpha/\beta)^r\beta^N\sqrt{d_u}
 \le \beta^N\sqrt{d_u/m}. \tag{2}
$$

For the first assertion see `Walk64.jump`. For (2), `Walk64.terminalColumns` retains the column estimate from the same `Low.propagate` invocation. In the [pinned source](https://github.com/Neverbornex/erdos64-cycle-lengths/blob/ac503569af883b49de8f28cb9f7a6839b3316286/high-girth/GirthExistence.lean), `Path.run` sums over last edges $(v,u)$ against a test vector on neighbors of $u$, with the starting edge held fixed. Use the all-ones test vector. Its squared norm is $d_u$. The matrix `Path.legal` includes all simple paths because it excludes only short repetitions. Its internal weights have a common scale raised to power $N$, cancelled in `ColumnBound`. Entrywise domination by the legal paths gives the first inequality. The gain condition gives the second. Neither propagation assertion requires minimum degree three.

## 4. The sequence of missing lengths

First use Section 3 with $T=4096$, $Q=K$, $\alpha=a$, $\beta=a'$ and $M=2^{36}=16K^2$ in place of $m$. The gain $4Ma^{4096}\le(a')^{4096}$ is included in `Check64.opening`. Thus $S_{j+1}\le(a')^j/M$ for $4096\le j<K$.

Put $T_h=K16^h$ and choose the unique $i\ge0$ with $2T_i<q\le32T_i$. The half-open intervals partition $(2K,\infty)$. Define

$$
 \alpha_0=c,\quad \alpha_{h+1}=\alpha_h+\frac{35.7+7h}{T_h},
 \qquad m_h=2^{49+10h}.
$$

For $0\le h<i$ take the step from $T_h$ to the absent length $T_{h+1}$ with rates $\alpha_h,\alpha_{h+1}$ and parameter $m_h$. For the **last** step take $T=T_i$, $Q=q=2N$ and

$$
 \alpha=\alpha_i,\qquad \beta=\alpha_i+\frac{36.4+7i}{T_i},\qquad m=2m_i .
$$

All used lengths are powers of two at most $q$. At intermediate steps $16T_{h+1}^2\le m_h$. At the last step $16q^2\le 16(32T_i)^2\le 2m_i$. The limit of the ordinary rates is

$$
 \alpha_\infty=c+\frac{35.7\cdot16/15+7\cdot16/225}{K}<0.999389 .
$$

The final increase exceeds the ordinary increase by $0.7/T_i$, which is smaller than the next ordinary increment, so $\beta<\alpha_\infty$. The gain inequalities follow from $\log(y/x)\ge y-x$ for $0<x\le y\le1$ and $\log 2<0.7$, using natural logarithms. The factors $4m_h$ and $8m_i$ have binary logarithms $51+10h$ and $52+10i$, respectively.

It remains to verify the short budgets. Write $u=a'/c$. Earlier blocks only get cheaper as rates increase. The first extension contributes at most $80/[M(1-u)^2]$ to $B$ by the geometric series. An ordinary completed block $h$ contributes at most $40T_{h+1}(T_{h+1}+1)/m_h$. Therefore at every start $T_j$ up to and including $T_i$ we have

$$
 B(T_j,\alpha_j)\le0.64+\frac{80}{M(1-u)^2}
 +\frac{40}{2^9}\left(1+\frac1{16K}\right)\frac43 <1 .
$$

This proves by induction that all uses of Section 3 are valid. The final block requires no further short budget. For $L$, each ordinary block costs at most $2T_{h+1}/m_h$, and the final block contributes at most $2q/(2m_i)=q/m_i\le 2T_{i+1}/m_i$. Since $\rho$ exceeds all the rates on these new blocks and also exceeds $c$,

$$
 L(q,\rho)\le0.000407+\frac{2}{M(1-u)}
       +\frac{2\cdot16K}{2^{49}}\frac{64}{63}<2\epsilon .
 \tag{3}
$$

The series ratios in these two estimates are $16^2/2^{10}=1/4$ and $16/2^{10}=1/64$. The larger estimates including all future ordinary blocks are numerical bounds, with no assumption about cycles beyond $q$.

## 5. Truncated simple paths

Give the length-zero path at $v$ mass $s_v=\sqrt{\max(1,d_v)}$. Put $t_v=zw_v$. The weight of a simple path $(v_0,\ldots,v_j)$ is $s_{v_0}\prod_{h<j} t_{v_h}$. Only paths of length at most $N=q/2$ are retained. The source weights prevent a loss at vertices of large degree.

Let $h_{vu}$ be the total retained weight of paths with last edge $vu$ and $a_u=s_u+\sum_{v\sim u}h_{vu}$. Extending to $u$ after $v$ and excluding immediate reversal gives

$$
 h_{vu}=t_v(a_v-h_{uv})-b_{vu}-e_{vu}.
$$

Here $b_{vu}$ counts invalid extensions repeating $u$, and $e_{vu}$ counts simple extensions of length $N+1$. Each is measured with the extended weight. Write $p_d=\max(d-1,0)$. Then

$$
 \sum_{v\sim u} b_{vu}\le t_u\epsilon\big[d_us_u+p_{d_u}(a_u-s_u)\big] .
 \tag{4}
$$

Indeed, the suffix following the previous occurrence of $u$ closes a simple cycle of length $k\le N+1\le q$. Its multiplier is $t_u z^{k-1}$ times the internal cycle weight. For a zero-length prefix, sum on both sides of the return matrix using the all-ones vector of squared norm $d_u$. For any other prefix both cycle neighbors of $u$ avoid the preceding prefix vertex because the path was simple until the last step. Use the indicator omitting that neighbor, of squared norm $d_u-1$. Allowing all other traversals increases the bound. Now apply (3).

The error at the truncation is also small. In (2) a path starting at $v$ still needs the factor $z^{N+1}s_v w_v$. The squared norm of the vector with coefficients $s_v w_v$ on the starting arcs is $\sum_v d_v^2 w_v^2\le9n/4$. Hence

$$
 \sum_{v\sim u} e_{vu}
 \le \frac{3z}{2\sqrt{m}}\sqrt n\,s_u(\beta/\rho)^N
 <0.01s_u .
 \tag{5}
$$

In fact $N\ge10240b$, $\log(\rho/\beta)>0.000035$ and $\log\sqrt n<0.35b$. Since $0.000035\cdot10240>0.35$, the factor $\sqrt n(\beta/\rho)^N$ is below one, and $\sqrt m\ge2^{25}$.

## 6. A positive definite matrix and the contradiction

Set $c_{vu}=b_{vu}+e_{vu}$ and $A=1.335$. We have $(1-t_ut_v)^{-1}\le(1-z^2/4)^{-1}<A$. Eliminating the reverse orientation yields

$$
 h_{vu}=\frac{t_va_v-t_vt_u a_u-c_{vu}+t_v c_{uv}}{1-t_ut_v}.
$$

Set $x_u=t_u a_u>0$ and form the symmetric matrix $J$ with off-diagonal entries $-1/(1-t_ut_v)$ on edges and zero on nonedges, and diagonal entries

$$
 J_{uu}=\frac{1+A t_u\epsilon p_{d_u}}{t_u}+
       \sum_{v\sim u}\frac{t_v}{1-t_ut_v}.
$$

Substitute into the identity for $a_u$, discard the nonnegative terms containing $t_v c_{uv}$ and apply (4) and (5). This gives

$$
 (Jx)_u\ge s_u\big[1-A(t_u\epsilon d_u+0.01)\big]>0
$$

since $d_u t_u\le3z/2$. Thus $J$ is positive definite by the identity

$$
 f^\top J f=\sum_u (Jx)_u f_u^2/x_u
 +\sum_{uv\in E(H)}(-J_{uv})x_ux_v(f_u/x_u-f_v/x_v)^2 .
$$

Take $y_u=1+t_u$. The contribution of each neighbor to $(Jy)_u$ is $-1$, since $t_v(1+t_u)-(1+t_v)=-(1-t_ut_v)$. Consequently

$$
 0<y^\top Jy=\sum_u g(d_u),\qquad
 g(d)=(1+t)\big[1/t+1-d+A\epsilon p_d(1+t)\big],
 \quad t=z/\max(2,d-1).
$$

We claim $g(d)\le1.5(3-d)_+-0.0005$. For degrees $0,1,2,3$ the ceilings of $10^6 g(d)$ are respectively $4499137,2998848,1499173,-502$. For $d\ge4$ we have $1+t<1.334$ and

$$
 g(d)=(1+t)(d-1)\big[-0.000576+A\epsilon(1+t)\big]
 \le-0.00021(d-1).
$$

It follows that $0<1.5D(H)-0.0005n$, contradicting the hypothesis of Theorem 1.

## 7. Verification boundary

The [formal statements](../../Girth31/Main31.lean) cover Theorem 1, both packing corollaries and the minimum-degree specialization. The [reproduction guide](../../Girth31/README.md) identifies all inputs. The formal argument includes the graph-to-table comparison, propagation to arbitrary orders, the terminal column estimate, the path decomposition and the deficit and deletion arguments. The original source of the propagation lemma is pinned separately. The machine-checked proof works directly with the signed real moments and handles the supremum at 62 without an attainment hypothesis. See the [paper](../../Manuscript/Girth31.pdf), Appendix A.

The [Python checker](check.py) independently recomputes rational constants. The graph theorem needs neither its output nor the separate congestion certificate. The formalization here covers the hypotheses stated at the top of this page. Other local assumptions in the earlier [walk note](../Walk/Proof.md), the random-walk estimates and the proposed girth-six extension are outside the formal result.
