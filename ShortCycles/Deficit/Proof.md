# A degree deficit and a packing theorem for Erdős 64

Working proof, 27 December 2026. All graphs are finite, nonempty, simple and undirected. Call a cycle dyadic if it is simple and its length is a power of two. The following argument uses the two short-return certificates proved in the accompanying sections. It does not assume cubicity, planarity, connectivity or minimality.

## The result

Let $G$ be a graph on $n$ vertices with minimum degree at least three and no dyadic cycle.

* **Short cycles survive edge deletions.** Removing any set of at most $n/11200$ edges leaves a cycle of length at most 30. Consequently every maximal packing of edge-disjoint cycles of length at most 30 has more than $n/336000$ members. In a cubic graph those cycles are vertex-disjoint.
* **Many edges carry repeated lengths.** More than $n/11200$ distinct edges $e$ admit an integer $3\le k\le31$ for which more than $2^{k-21}$ different $k$-cycles contain $e$. The integer can vary with the edge. At girth at least 29 this means at least 257 cycles of length 29, 513 of length 30, or 1025 of length 31 on each such edge. At that girth the first conclusion also forces a packing consisting entirely of 30-cycles.
* **A random walk reaches the packing quickly on average.** From the degree-proportional distribution, the expected time to traverse an edge of any given maximal packing above is below 34000 steps.
* At girth at least 31 such a graph cannot exist.

The multiplicity assertion counts cycles without a choice of orientation or initial vertex. For $k<21$ even one cycle qualifies. For lower girths the assertion concerns how many distinct edges qualify. A simple cycle can use several of those edges.

Here is the stronger intermediate assertion with no minimum-degree assumption. Write
$$
 D(H)=\sum_{v}(3-d_v)_+,\qquad E_+(H)=\sum_v(d_v-3)_+,
 \qquad d_v=\deg_H(v).
$$
If $H$ has no dyadic cycle and meets **either** of these hypotheses,

1. $H$ has girth at least 29 and no cycle of length 30, or
2. for every $k$ from 3 to 31, each edge of $H$ belongs to at most $2^{k-21}$ distinct $k$-cycles,

then
$$
 \boxed{D(H)>\frac{|V(H)|}{5600}+\frac{E_+(H)}{12000}.} \tag{D}
$$

Indeed, if we delete $s$ edges from $G$, retaining all vertices, the resulting graph has $D(H)\le 2s$. The first application of (D) follows by taking any edge set hitting all cycles of length at most 30. The union of any maximal edge-disjoint packing of those cycles is such a set, since every remaining short cycle could otherwise be added. In degree three two edge-disjoint cycles cannot share a vertex. If the original graph has girth at least 29, it is enough to take a packing maximal among 30-cycles. Removing its edges leaves girth at least 29 with no 30-cycle, again meeting hypothesis 1. For the second application, delete all qualifying edges. The remaining edges cannot acquire any new cycles through deletion, so hypothesis 2 holds. This proves the stated conclusions once (D) is established.

## 1. The small return sum

For an arbitrary $H$ put $w_v=1/\max(2,d_v-1)$, including at vertices of degree less than three. At a vertex $v$ index a matrix $A_{v,k}$ by its neighbors. For a simple cycle of length $k$ based at $v$, with first and last neighbors $a,b$, give its traversal weight equal to the product of $w_u$ at all its vertices other than $v$. Sum these weights in entry $(a,b)$. Include both traversals. Put $S_k=\max_v\|A_{v,k}\|_2$, using zero for empty matrices and for $k<3$. The norm here is the Euclidean operator norm.

Under either hypothesis of (D) we will use
$$
 \rho=0.99949,\quad z=1/\rho,\quad
 \sum_{k=1}^{n}z^{k-1} S_k\le 0.00021=:\epsilon,
 \qquad n=|V(H)|. \tag{9}
$$

Here are the details linking (9) to the accompanying proofs. For an edgeless graph (D) and (9) are immediate. Otherwise take the root maxima only over nonempty stars. Apply Sections 2–6 of *What a counterexample to Erdős 64 must contain* under hypothesis 1. No even simple cycle of length at most 32 can then occur, and no odd cycle of length at most 27 occurs. This is sufficient even when 29-cycles are present. Under hypothesis 2 apply its variant *How many short cycles must meet on one edge?* instead. Use the current $w_v$ for every internal turn. We check the changes needed for small degrees.

* For degree two the turn block has eigenvalues $\pm1/2$ and for degree one it is zero. Thus the contraction and $2B^2\preceq I+B$ still hold. The row sums are at most one, enough for the prefix bound. The overlap proof uses the entrywise inequality $B^2\le I/2+B$, which continues to hold.
* A diagonal return through a neighbor $u$ uses a vector of squared norm $(d_u-1)w_u^2\le 1/2$. In the insertion estimate each of the two row or column norms is at most $\sqrt{w_u}$, and the original turn has weight $w_u$. This gives exactly the same upper bounds for tails and insertions.
* The initial return estimates, signed interpolation, simultaneous comparison and resulting tables therefore apply. The propagation implication in Section 7 uses `Frame` with precisely the truncated weights above, and has no minimum-degree premise. The minimum-degree survival step of that section is replaced below.

To obtain (9) use the same first jump with $a=0.99240$, $b=0.99881$, $K=65536$, $M=2^{36}$ and missing length $K$. For the later jumps take $T_i=K16^i$ and the missing length $T_{i+1}$ at step $i$. Use $c'=0.99891$ for the initial rate of these later jumps, $m_i=2^{48+10i}$ and increments $(35+7i)/T_i$ as before. In the notation of Section 6, the exact return tables give $B(4096,c')\le0.64$ and $L(4096,c')\le0.000418$ in both cases. Put $u=b/c'$. The same geometric sums as in Section 7 give
$$
 \begin{aligned}
 c'+(35\cdot16/15+7\cdot16/225)/K &<\rho,\\
 0.64+\frac{80}{M(1-u)^2}+\frac{40}{2^8}(1+1/(16K))\frac43 &<1,\\
 0.000418+\frac{2}{M(1-u)}+\frac{2\cdot16K}{2^{48}}\frac{64}{63} &<2\epsilon .
 \end{aligned}
$$
These comparisons are checked by `Deficit/check.py`. Thus each jump is available and the second sum $L$ is bounded by $2\epsilon$ at every cutoff. Taking a cutoff at least $n$ and increasing the rate to $\rho$ proves (9).

## 2. From self-avoiding paths to a matrix on the vertices

Set $t_v=zw_v$. For a simple path $(v_0,\ldots,v_j)$ give it weight $\prod_{i<j} t_{v_i}$. This includes the starting vertex and omits the last one. For every oriented edge $vu$, let $h_{vu}$ be the total weight of all simple paths ending with this edge. Let $a_u=1+\sum_{v\sim u}h_{vu}$, which counts all simple paths ending at $u$, including the path of length zero.

Extend each simple path ending at $v$ to $u$, excluding paths that just arrived from $u$. The only invalid extensions repeat $u$. Write $b_{vu}$ for their total extended weight. Exactly
$$
 h_{vu}=t_v(a_v-h_{uv})-b_{vu},\qquad b_{vu}\ge0.
$$
With $p_d=\max(0,d-1)$ we claim
$$
 \sum_{v\sim u}b_{vu}\le
 t_u\epsilon\{d_u+p_{d_u}(a_u-1)\}. \tag{10}
$$
Indeed split each invalid extension at the previous occurrence of $u$. This gives a simple prefix ending at $u$ and a simple cycle based at $u$ of length $k\ge3$, since the extension is the first repetition and an immediate reversal was excluded. The multiplier for a specified traversal is $t_u z^{k-1}$ times its weight in $A_{u,k}$. If the prefix is empty, summing over all traversals costs at most $t_u z^{k-1}d_u S_k$ by testing on the all-ones vector. For a nonempty prefix, let $w$ be the preceding vertex just before $u$. **Both** neighbors of $u$ on the cycle differ from $w$. Each occurs after the first $u$ and before its second occurrence, on a path that was simple before the extension. Testing on the indicator of $N(u)\setminus\{w\}$ therefore replaces $d_u$ by $d_u-1$. Relaxing the remaining disjointness constraints only raises the bound. Sum over prefixes and use (9) to get (10).

Eliminating the opposite orientation gives
$$
 h_{vu}=\frac{t_v a_v-t_vt_u a_u-b_{vu}+t_v b_{uv}}{1-t_vt_u}.
$$
Here $t_v\le z/2$ so $1/(1-t_vt_u)<A=1.335$. Let $x_u=t_u a_u>0$ and define a real symmetric matrix $Q$ by
$$
 Q_{uv}=-\frac{1}{1-t_ut_v}\quad(u\sim v),\qquad
 Q_{uu}=\frac{1+A t_u\epsilon p_{d_u}}{t_u}
          +\sum_{v\sim u}\frac{t_v}{1-t_ut_v},
$$
with all other entries zero. Substituting the last expression for $h_{vu}$ into $a_u$, discarding the nonnegative terms with $b_{uv}$ and using (10) gives
$$
 (Qx)_u\ge 1-A t_u\epsilon d_u>0.
$$
For the strict inequality $d_u t_u\le3z/2$ suffices. Thus $Q$ is positive definite. In detail, for every real vector $r$,
$$
 r^\top Q r=\sum_u \frac{(Qx)_u}{x_u}r_u^2
 +\sum_{uv\in E(H)}(-Q_{uv})x_u x_v
          (r_u/x_u-r_v/x_v)^2.
$$

## 3. A test vector that cancels the edge terms

Take $y_u=1+t_u$. Each neighbor in the expression for $(Qy)_u$ contributes exactly $-1$, since
$$
 \frac{t_v(1+t_u)-(1+t_v)}{1-t_ut_v}=-1.
$$
Consequently $0<y^\top Q y=\sum_u g(d_u)$, where for $t=z/\max(2,d-1)$,
$$
 g(d)=(1+t)(1/t+1-d)+A\epsilon p_d(1+t)^2.
$$
The bound we need is
$$
 g(d)\le1.5(3-d)_+-0.000268-0.000130(d-3)_+. \tag{11}
$$
For $d=0,1,2,3$ the ceilings of $10^6g(d)$ are respectively $4499236,2998980,1499356,-268$. For $d\ge4$, $1+t<1.334$, so
$$
 g(d)=(1+t)(d-1)(-0.00051+A\epsilon(1+t))
 \le-0.000135(d-1),
$$
which implies (11) starting at four. All comparisons are rational. Summing gives
$$
 1.5 D(H)>0.000268 n +0.000130 E_+(H).
$$
This proves (D), hence the packing and multiplicity statements.

## 4. A bound on the time to encounter a short cycle

Let $F$ be any set of edges of $G$ such that $H=G-F$ satisfies either hypothesis of (D). In particular $F$ can be the union of the cycles in any maximal edge-disjoint packing of cycles of length at most 30, or the set of all qualifying edges in the multiplicity assertion. Write $d^0_u=\deg_G(u)$, $d_u=\deg_H(u)$ and $r_u=d^0_u-d_u$. Let $P_F$ be the transition matrix of simple random walk on $G$ killed when attempting an edge in $F$. A surviving transition from $u$ to a neighbor has probability $1/d^0_u$.

**Spectral conclusion.** The spectral radius of $P_F$ is strictly less than $1-1/34000$. Consequently a simple random walk started in the degree-proportional distribution on $G$ satisfies
$$
 \Pr(\text{no edge of }F\text{ in the first }s\text{ steps})
 \le(1-1/34000)^s .
$$
Its expected time to the first traversal of an edge in $F$ is less than 34000 steps. This bound does not require mixing or connectedness. The starting distribution matters.

To see this, apply positive definiteness of $Q$ to the vector with entries $y_u f_u$ for arbitrary nonzero real $f$. The diagonal and edge terms can be regrouped as
$$
 0<\sum_u g(d_u) f_u^2
  +\sum_{uv\in E(H)}\frac{(1+t_u)(1+t_v)}{1-t_ut_v}(f_u-f_v)^2.
$$
For an edgeless $H$ the conclusion is immediate. The edge coefficient is below $1.501^2\cdot1.335<3.01$. From (11), $(3-d_u)_+\le r_u$ and $d_u\le3+(d_u-3)_+$ we get
$$
 g(d_u)\le1.5r_u-0.000089d_u
 \le1.5001r_u-0.000089d^0_u .
$$
It follows that
$$
 \sum_{uv\in E(H)}(f_u-f_v)^2+\sum_u r_u f_u^2
 >
 \frac{1}{34000}\sum_u d^0_u f_u^2
$$
because $0.000089\cdot34000>3.01$. The left side is the quadratic form of $I-P_F$ in the inner product weighted by $d^0$. Thus the largest eigenvalue of the self-adjoint $P_F$ is below $1-1/34000$. Nonnegativity gives the same bound on the absolute values of all eigenvalues by testing on $|f|$. The survival probability is $\langle\mathbf1,P_F^s\mathbf1\rangle$ in the normalized degree measure. The operator bound and a geometric sum prove the assertion.

There are two more useful consequences.

* Taking $f=1$ before replacing $1.5001$ by $3.01$ gives $|F|>|E(G)|/16856$. This complements the bound in terms of the number of vertices.
* With the degree-proportional measure, the fraction of vertices at distance at least $s$ from the set of endpoints of $F$ is at most $(1-1/34000)^s$. Every walk starting at such a vertex survives at least $s$ steps. In cubic graphs this is the ordinary vertex fraction.

For a routing argument one can therefore find many short cycles and control travel to their union. The estimates say nothing about whether the walk can leave one cycle and reach a different one on a simple route with a prescribed length.

## 5. Exact scope

The supporting Lean checks cover two finite tables, the signed scalar recurrence, propagation, and the original survival implication. The new rate comparison and degree constants are checked in Python with exact rational arithmetic. The small-degree adaptation, the simple-path matrix proof and the passage to packings are written arguments. There is no end-to-end Lean declaration of (D). The proof does not show that the cycles can be connected with the lengths required to produce a dyadic cycle. In particular, the full Erdős–Gyárfás conjecture remains unresolved by these results.
