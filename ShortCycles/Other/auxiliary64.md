# A fixed positive excess of cubic vertices in a minimal Erdős–Gyárfás counterexample

*Working argument for independent checking, 27 December 2026*

A dyadic cycle is a simple cycle of length $2^k$ with $k\ge2$. All graphs below are finite, simple and undirected unless an orientation is specified.

**Claim.** There is an absolute $\epsilon>0$ such that, if a nonempty graph of minimum degree at least three with no dyadic cycle exists, then every such graph $G$ minimizing first the number of vertices and then the number of edges satisfies

$$
 \#\{v\in V(G):\deg_G(v)=3\}\ \ge\ (2/3+\epsilon)|V(G)|.
$$

The auxiliary graph and local substitutions below follow Ducoffe–Dumitru and Ivaj. The initial polynomial bound adapts Ivaj's marked-path argument. The additional steps are to discard all unpaired edges before estimating the deficit, to bound the size of a subdivided hexagonal wall using the forbidden intervals of weighted cycle lengths, and to amplify the polynomial deficit by balanced separators. The only deep external theorem needed in the proof is the polynomial grid-minor theorem.

## 1. The auxiliary graph and its costs

Write $H$ for the set of vertices of degree at least four and $D$ for those of degree three. Put $h=|H|,\ \ell=|D|,\ n=h+\ell,\ d=\ell-2h$. The set $H$ is independent, since deleting an edge inside $H$ would contradict minimality. Every $x\in D$ has a neighbor in $D$, since otherwise deleting $x$ works. Put
$$
 t_x=|N(x)\cap H|,\qquad
 \sigma=\sum_{x\in D}(2-t_x),\qquad
 s=\sum_{v\in H}(\deg_G(v)-4).
$$
Counting edges between $H$ and $D$ gives $2d=s+\sigma$. If $h=0$, the claim holds for any $\epsilon\le1/3$. Assume henceforth that $h>0$.

For each $x\in D$ with $t_x=2$, join its two high neighbors in a graph $M$ on $H$, calling $x$ the midpoint of the edge. Two midpoints of the same edge would give a four-cycle, so $M$ is simple. Every cycle in $M$ doubles to a simple cycle of $G$. Consequently $M$ has no dyadic cycle and is 2-degenerate, since any nonempty subgraph of minimum degree at least three would give a smaller counterexample.

Pair two edges of $M$ whenever their midpoints are adjacent. A midpoint has just one neighbor in $D$, so the pairs are disjoint as sets of edges. The two edges in a pair share precisely one endpoint. Indeed, if their four endpoints were distinct, deleting the two midpoints would decrease the degree of each affected high vertex by just one and leave every other surviving degree unchanged. Two common endpoints would contradict simplicity of $M$.

Delete all unpaired edges, retaining every vertex of $H$, to obtain $F$. If $b$ edges were deleted, then
$$
 b\le \sum_{x\in D,\ t_x\le1}(3-t_x)\le 2\sigma.
$$
This holds because the unique neighbor in $D$ of each unpaired midpoint has $t_x\le1$.

At a vertex of $F$, call an unordered pair of incident edges a turn. Give a turn cost one when the edges are paired and cost two otherwise. A cycle $C$ of $r$ edges, with $a$ paired turns, has cost
$$
 L(C)=2r-a.
$$
All integral lengths from $L(C)$ to $U(C)=3r-2a$ occur in $G$. To see this, start with the doubled cycle of length $2r$. At each of the $a$ pairs represented twice, the two midpoints are consecutive around their shared high vertex and can shortcut that vertex, saving one edge. At each of the remaining $r-2a$ edges, insert its absent mate between its midpoint and the shared high endpoint, adding one edge. The inserted midpoints are distinct and outside the original cycle. A shortcut uses both incidences at the omitted vertex and hence never conflicts with an insertion. Two insertions on opposite sides of one surviving vertex are also allowed. Thus every choice yields a simple cycle.

Since $2a\le r$, we have $3U(C)-4L(C)=r-2a\ge0$. It follows that for every power $P=2^k,\ k\ge2$,
$$
 \boxed{L(C)\notin[3P/4,P].} \tag{1}
$$
The same statement holds in every subgraph when turn costs are inherited from $F$. A missing mate in a subgraph still exists in the original graph.

Orient $F$ from earlier to later in a degeneracy order with outdegree at most two. At each vertex keep up to two incoming arcs, deleting only the excess. Write $J$ for the resulting spanning graph. Indegrees and outdegrees are at most two, and $\Delta(J)\le4$. For a nonempty induced subgraph $X$ of $J$, put $K(X)=2|V(X)|-|E(X)|$. If $i_v,o_v$ denote the incoming and outgoing counts **before** trimming, then
$$
 \begin{aligned}
 K(J)
 &=\sum_{v\in H}(2-i_v)_+\\
 &\le\sum_{v\in H}(4-i_v-o_v)_+\\
 &\le\sigma+2b\le5\sigma\le10d .
 \end{aligned} \tag{2}
$$
Indeed, in passing from $G$ to $M$ the high incidences lost are exactly those to vertices with $t_x=1$, and deleting the unpaired edges costs another $2b$ incidences.

## 2. A polynomial lower bound for every induced deficit

We prove that with $m=|V(X)|$, $K=K(X)$,
$$
 m\le 2\cdot16^4 K^6 . \tag{3}
$$
This deliberately weak version of Ivaj's estimate suffices. Split each vertex into its outgoing and incoming copies and join the appropriate copies for every arc. This bipartite graph has maximum degree two. Color each path or even cycle alternately red and blue. After identifying the copies again, each color has indegree and outdegree at most one and no directed cycle. Each therefore partitions the vertices into directed paths, counting singleton paths. The total number of paths of both colors is $K$, in particular $K\ge2$.

Partition the topological order into consecutive blocks of $K$ vertices, except possibly the last. For each unordered pair $R,T$ of distinct paths of one color, merge their vertices in topological order. Replace each internal vertex by a run of positions equal in size to the cost of its turn on its path. Use two positions for every endpoint and singleton. Number these positions from zero. Let $W_{RT}$ be the total number of positions. Mark every position of a block in this list when some connected component of the induced graph on that block meets both paths. Denote the marked set by $E_{RT}$. A path meets a block in a contiguous segment, so its positions there all belong to the same component.

Let $A=\sum_{R,T}|E_{RT}|$. For a block component on $u$ vertices meeting $p$ red and $q$ blue paths, write $w=p+q$. There are $u-p$ red and $u-q$ blue edges in this component, since all the path segments are connected. Its contribution to $A$ is at least $u(w-2)$, counting one position per vertex per partner path of the same color. This is at least $2u-w$. For $w\ge4$ the inequality is immediate. For $w=2$, the count $2u-2$ of edges forces $u=1$ by 2-degeneracy. For $w=3$, the count $2u-3$ forces $u\le3$. Otherwise deleting vertices of current degree at most two until four remain leaves at least five edges on those four vertices, which forces a four-cycle in $M$.

Summing $w$ over a single block gives at most $K$. Hence
$$
 A\ge2m-K\lceil m/K\rceil\ge m-K,\qquad
 \sum_{R,T} W_{RT}\le 2Km,\qquad
 \#\{R,T\}\le K^2/2 .
$$
The middle inequality follows since each color covers the vertex set once and each path is counted once for each other path of its color.

Two marks of a pair $R,T$ in different blocks give a cycle by joining the paths in both blocks via shortest paths between their block segments, then using the portions of $R,T$ between the links. Each link has its interior outside both paths and the two links lie in disjoint blocks. For marked positions $x<y$ so chosen, the resulting simple cycle $C$ satisfies
$$
 |L(C)-(y-x)|\le4K .
$$
Indeed the strictly intermediate blocks contribute identical turns. The two end blocks contribute between zero and $4K$ to each quantity. Two marks in just one block have distance at most $2K$.

Let $S$ be the least power of two at least $4K$. Translate each fixed marked set by all $2^j$ offsets
$$
 S\sum_{i=0}^{j-1}a_i16^i,\qquad a_i\in\{0,7\}.
$$
For two distinct offsets whose highest differing digit is $t$, and $Q=S16^t$, their absolute difference is between $6Q+S$ and $8Q-S$, because the smaller digits change $7Q$ by at most $7(Q-S)/15$. Such a difference is impossible for marks of the same pair. It exceeds the within-block width, and for different blocks it forces $L(C)\in[6Q,8Q]$, violating (1). The translated sets are therefore disjoint, and fit within $W_{RT}+S16^j$ positions. Summing yields
$$
 2^j A\le 2Km+\tfrac12 K^2 S16^j.
$$
For $m\ge2K$, take $8K\le2^j<16K$. The left side is at least $4Km$, and $S<8K$. Thus $m\le 2K^2 16^j\le 2\cdot16^4 K^6$. For $m<2K$ this bound is immediate.

## 3. A weighted wall obstruction

**Lemma.** Suppose a graph $Y$ on $m\ge1$ vertices has costs in $[1,2]$ assigned to its turns, and the sum of turn costs of every simple cycle satisfies (1). If $Y$ contains a subdivision of an $r$-by-$r$ hexagonal wall as defined below, then
$$
 r\le 7+1296\lceil\log_2 m\rceil. \tag{4}
$$

For clarity, use the following wall in the square lattice. The cell with row $i$ and column $j$, for $0\le i,j<r$, has $x=2j+i$ and the six successive boundary vertices
$$
 (x,i),\ (x+1,i),\ (x+2,i),\ (x+2,i+1),\ (x+1,i+1),\ (x,i+1).
$$
Take the union of their boundaries. It is subcubic and lies inside a $3r$-by-$3r$ square grid. Distinct cells meeting at a vertex also share an edge, and the differences of indices of adjacent cells are
$\pm(1,0),\ \pm(0,1),\ \pm(1,-1)$.
Work in the specified subdivision in $Y$. Assign to each wall edge the length of the corresponding subdivided path. Let $W(f)$ be the sum of the six edge lengths of a cell $f$. This is an ordinary cycle length, so $6\le W(f)\le m$.

Fix a real number $W\ge6$. A row or column is intact at $W$ if every cell on it has $W(f)\le W$. We first show that a particular family of unions of such cells has short boundary. Choose one intact column as a spine, and on any selection of intact rows with pairwise differences at least three, add one tooth per row. A tooth is a contiguous run of cells starting next to the spine and extending in one horizontal direction. Its length and direction may vary by row.

Add the spine cells in order and then each tooth from the spine outwards. The first cell has a simple boundary. Each later cell meets the existing union in a single path of one or two consecutive wall edges. This follows from the six neighbor differences. The first cell of a tooth can touch the spine in two adjacent edges, and all later cells of the tooth have only their predecessor as a neighbor in the existing union. The spacing prevents contacts between teeth. Thus the boundary remains a single simple cycle at each step, including upon subdivision. The new cycle replaces one boundary path with another. Only its two endpoints can have changed turns among the retained vertices. The increase in cost is at most $2W+2\le3W$.

Take the least dyadic $P\ge12W$, so $P<24W$. The first boundary has cost at most $2W<3P/4$. If a later boundary first reaches $3P/4$, its cost is below $3P/4+3W\le P$, contrary to (1). Thus the final ordinary perimeter of any such comb is at most its cost and strictly less than $18W$.

Now suppose there are at least eight intact columns at $W$. Choose two at distance at least seven. Consider all rows intact at $W$ which cease to be intact at $W/2$. On each such row choose a witness cell $f$ with $W(f)>W/2$, and choose one of the two columns at distance at least four from $f$. At least one sixth of these rows have the same chosen column and same residue modulo three. Use these rows for a comb with that column as its spine.

For each chosen row, a wall edge of its witness has length greater than $W/12$. Extend the tooth to the witness cell. If the chosen edge is the edge shared with the preceding cell, instead stop the tooth one cell earlier. In either case this edge belongs to the boundary. The distance of at least four ensures that no other spine cell hides the edge, and the tooth spacing prevents the edge from being hidden by another tooth. All these edges are distinct. The perimeter bound shows that there are fewer than $216$ such teeth. Thus at most $1296$ rows are lost when passing to $W/2$. Interchanging the two indices gives the same estimate for lost columns whenever there are at least eight intact rows. The neighbor differences are invariant under this interchange and the argument uses no symmetry of the assigned edge lengths.

Start at $W=m$ and halve at most $\lceil\log_2 m\rceil$ times, stopping as soon as fewer than eight rows or fewer than eight columns are intact. If $W<6$ there are no intact rows or columns, so this process stops. The preceding estimates prove (4).

**Consequence.** There are absolute constants $C,a>0$ such that every such $Y$ has a vertex set of size at most
$$
 C(\log(2m))^a \tag{5}
$$
whose removal leaves components of size at most $m/2$.

Indeed, by the [polynomial grid-minor theorem of Chekuri and Chuzhoy](https://arxiv.org/abs/1305.6577), a graph of sufficiently large treewidth $t$ contains a square grid minor of side at least $c_1 t^\delta$ for fixed $c_1,\delta>0$. A grid of side $3r$ contains the wall above as a subgraph. Every minor model of a subcubic graph gives a subdivision of that graph as a subgraph. In each disjoint connected branch set, choose one attachment for each incident modeled edge and a tree joining the at most three attachments. Its median, or the repeated attachment when attachments coincide, supplies a branch vertex with internally disjoint arms to the attachments. Hence (4) bounds $t$ by a fixed power of $\log(2m)$, up to an absolute factor. No cycle lengths are transferred through a contraction.

For the separator, take a tree decomposition of width $t$, assigning every graph vertex to one bag containing it. Weight each tree node by the number of assigned vertices. A weighted centroid leaves at most half the weight in each remaining tree component. The bag at the centroid separates the graph by the connected-bag and edge-cover properties of a tree decomposition, and has at most $t+1$ vertices. This proves (5).

## 4. From a polynomial to a linear deficit

Apply (5) to any induced $X$ of $J$. Its cycles retain (1). Put $\rho(X)=K(X)/m$ and $c=(2\cdot16^4)^{-1/6}$. By (3), $\rho(X)\ge c m^{-5/6}$.

Choose a sufficiently large constant $N$ so that for $m>N$ the separator size $s_X$ from (5) is at most $m/2$. Let $X_i$ be the components after removing the separator. At most $4s_X$ edges touch it, since $\Delta(J)\le4$. Thus
$$
 \sum_i K(X_i)\le K(X)+2s_X,\qquad
 \sum_i|V(X_i)|=m-s_X.
$$
At least one component $X'$ satisfies
$$
 \rho(X')\le\frac{K(X)+2s_X}{m-s_X}
 \le \rho(X)+8s_X/m ,
$$
where we used $0\le\rho(X)\le2$. Also $1\le |V(X')|\le m/2$. Descend from $J$ by this rule while the current order exceeds $N$. Each dyadic interval $(2^jN,2^{j+1}N]$ contains at most one order at which we make a step. Therefore the total possible increase in $\rho$ along the descent is at most
$$
 8C\sum_{j\ge0}\frac{(\log(2^{j+2}N))^a}{2^jN}
 \le C'\frac{(\log(2N))^a}{N}
$$
for an absolute $C'$, using convergence of $\sum_{j\ge0}2^{-j}(j+2)^a$. Increase $N$ once and for all so this is at most $(c/2) N^{-5/6}$. The final nonempty graph has order at most $N$, hence density at least $cN^{-5/6}$ by (3). This also covers $h\le N$ with no descent. Consequently
$$
 K(J)\ge\gamma h,\qquad \gamma=(c/2)N^{-5/6}>0.
$$
By (2), $10d\ge\gamma h$. Since $n=3h+d$ and $3\ell=2n+d$, we conclude
$$
 \boxed{\ell\ge\left(\frac23+\frac{\gamma}{3(30+\gamma)}\right)n.}
$$

## 5. Scope, sources and limitations

The claim restricts the distribution of degrees in a hypothetical minimal counterexample. Cubic graphs already satisfy the inequality, so this does not settle the unrestricted conjecture. The wall argument requires a whole multiplicative interval of forbidden weighted cycle lengths. Avoiding just the powers of two in the original graph gives no such hypothesis without the auxiliary substitutions. The proof is a written argument for review. No numerical value for a practical $\epsilon$, Lean certification, independent referee verdict or priority claim is supplied.

- [Ducoffe and Dumitru, *Towards a more structured search for Erdős–Gyárfás counter-examples*](https://arxiv.org/abs/2609.28594) introduced the auxiliary-graph approach used here.
- [Ivaj, *A polynomial excess of degree-three vertices in minimal counterexamples*, Sections 1–5](https://github.com/Ivaj1/erdos-64-cubic-blocks/blob/7eb565dda0b13d3999fbf0a8ab3c2559585de695/research/excess/note.tex) supplies the pairing, cycle substitutions, path marks and translation method adapted in Sections 1–2. Its [public review](https://erdosproblemaday.com/submission/bjz5pg) distinguishes the written proof from the partial formalization.
- [Chekuri and Chuzhoy, *Polynomial Bounds for the Grid-Minor Theorem*](https://arxiv.org/abs/1305.6577) is the external structural input in Section 3.
