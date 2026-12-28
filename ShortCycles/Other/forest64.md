# A parity identity for cubic graphs

Let $G=(V,E)$ be a finite simple undirected cubic graph. Write $Z(G)$ for its even edge sets. These are precisely the unions of vertex-disjoint cycles, with isolated vertices allowed. Define

$$
  A(G)=\#\{X\in Z(G):\text{every cycle of }X\text{ has length a power of two}\}.
$$

This count includes the empty set. Work over $\mathbb F_2$. Put
$$
 H=\sum_{j\ge0}t^{2^j},\qquad D=1+H,\qquad
 B=\frac{D Q(t^2)-1}{t}=\sum_{r\ge0} b_r t^r ,
$$
where $Q\in\mathbb F_2[[t]]$ is arbitrary with $Q(0)=1$. In particular $b_0=1$.

**Theorem.** For every such $Q$, the parity of $A(G)$ equals the parity of the number of spanning forests $F\subseteq E$ satisfying both conditions below.

1. Every tree of $(V,F)$ has even order.
2. Every component of $(V,E\setminus F)$ is a path whose length $r$ satisfies $b_r=1$. An isolated vertex is a path of length zero.

In particular, if $G$ has no cycle of power-of-two length, there is an odd number of these forests for each of the two choices below.

* For $Q=1$, the allowed lengths are $0,1,3,7,15,\ldots$, since $B=H/t$.
* For $Q=1/D$, the allowed lengths are $0,2,6,14,30,\ldots$. Indeed $D^2=D+t$, so $D(t^2)=D^2$, $1/D=H/t$, and $B=(1/D-1)/t$.

**Proof.** Assign weight zero to every cycle, and weight $b_r$ to a path of length $r$. For any edge set $R$ with maximum degree at most two let $w(R)$ be the product of these component weights. For a simple cycle $C_n$ put
$$
  a_n=\sum_{R\subseteq E(C_n)} w(R).
$$
We claim $a_n=[t^n]H$ for all $n\ge3$.

The full edge set contributes zero. In any proper subset of the cycle, a block consists of a run of $r\ge0$ present edges followed by one missing edge. Fix a cyclic orientation and a distinguished edge. The block containing that edge has $r+1$ possible offsets. Reading cyclically from the beginning of this block gives an ordered list of all remaining blocks after the first. Conversely the offsets and block lengths with total length $n$ specify exactly one subset. The factor for the first block is $t(B+tB')$, with ordinary formal derivative, and the remaining sequence contributes $1/(1+tB)$. Thus
$$
  a_n=[t^n]\frac{t(B+tB')}{1+tB}
      =[t^n]\frac{t(DQ(t^2))'}{D Q(t^2)}
      =[t^n]\frac tD=[t^n]H .
$$
Here $(Q(t^2))'=0$, $D'=1$, and $HD=t$. The calculation counts labelled subsets, so there is no division by a cycle length.

Multiplying the identity over the cycles of each $X\in Z(G)$ gives
$$
  A(G)\equiv\sum_{X\in Z(G)}\sum_{R\subseteq X} w(R)
       =\sum_{R:\,\Delta(R)\le2} w(R)\,\#\{X\in Z(G):R\subseteq X\}\pmod2 .
$$
If $F=E\setminus R$ contains a cycle, toggling its edges pairs completions without fixed points. If $F$ is a forest, a completion amounts to choosing $Y\subseteq F$ such that $\deg_Y(v)\equiv\deg_R(v)\pmod 2$ at all vertices, and taking $X=R\cup Y$. On each tree there is a unique solution exactly when the required odd degrees occur an even number of times. This follows by successively removing leaves, whose incident edge choice is forced. On a tree with vertex set $W$,
$$
  \sum_{v\in W}\deg_R(v)=3|W|-2(|W|-1)\equiv |W|\pmod 2 .
$$
Thus completions contribute exactly for even-order trees. Their absence of isolated vertices ensures $\Delta(R)\le2$. The weight $w(R)$ discards all complementary cycles and all forbidden path lengths. This proves the identity.

The two conclusions are separate. The argument does not require the same forest to work for both. Establishing the desired evenness of either forest count in an appropriate restricted class of graphs would force a power-of-two cycle there. Universal evenness is false in general.

## Refinement for complementary paths of even lengths

Consider the choice $Q=1/D$. The next identity groups forests by their leaf sets and cancels many possibilities.

Choose $L\subseteq V$, put $U=V\setminus L$, and let $M$ be a matching in $G[L]$. Define
$$
  A=G[L]-M,\qquad T=G[U],\qquad C=(V,E(L,U)).
$$
Call a component of $C$ marked if it contains an endpoint of $M$. We include isolated vertices in the component lists. Consider these three requirements.

1. $A$ is a linear forest, and every component has order $2^j-3$ for some $j\ge2$. The possible orders begin with $1,5,13,29$.
2. Both $T$ and $C$ are forests.
3. No component of $C$ contains two endpoints of $M$, even if they belong to different matching edges.

When these hold, form a multigraph $K$ with one root, a vertex for each component of $T$, and a vertex for each unmarked component of $C$. Add one edge from each $T$-vertex to the root. For every $u\in U$, add another edge from its $T$-vertex to its $C$-vertex if the latter is unmarked, and to the root otherwise. Distinct edges are kept even when they have identical endpoints.

**Refinement.** The parity of $A(G)$ equals the parity of the number of pairs $(L,M)$ satisfying the three requirements for which $K$ has an odd number of spanning trees. Thus a cubic counterexample admits such a pair. In fact the parity of the number of forests from the preceding theorem with leaf set $L$ and leaf-to-leaf edge set $M$ equals the parity of that spanning tree count when the three requirements hold, and is zero if any requirement fails.

**Proof.** Fix the leaf set $L$ of the spanning forest $F$, and its leaf-to-leaf edges $M$. Since $G$ is cubic, the leaves are precisely the internal vertices of nontrivial paths of $R=E\setminus F$. Each such path has at least two edges. Removing its two endpoints gives a component of $A$, proving requirement 1. In particular every edge with both ends in $U$ belongs to $F$, so $T$ is a forest.

At each $x\in L$, let $s_x=2-\deg_A(x)$. To complete $R$, choose $s_x$ neighbors in $U$ as endpoints, disjointly over all $x$. A vertex of $L$ incident to $M$ has exactly $s_x$ candidates, all forced. Every other vertex has $s_x+1$ candidates. The resulting $F$ consists of the components of $T$ with individual leaves attached, and separate two-vertex trees on $M$. For a component $J$ of $T$, there are $|J|+2$ edges from it to $L$ by cubicity. The enlarged tree has even order exactly when the number of selected endpoints in $J$ is even.

Use the vector space $\mathbb F_2^U$ with coordinate vectors $e_u$. Build a column matrix $W$ with $s_x$ columns for each $x$. For forced choices use the individual coordinate vectors of the chosen neighbors. Otherwise pick any distinguished candidate $u_0$ and use one column $e_{u_0}+e_u$ per remaining candidate $u$. For $s_x=0$ use no columns. The number of columns is twice the number of components of $A$.

Let $P$ be the matrix with a row for each component of $T$, equal to the indicator of its vertex set in $U$. The alternating matrix $B_*=I+P^{\mathsf T}P$ pairs two distinct coordinate vectors with value one exactly when they are in the same component of $T$. The Pfaffian
$$
       \operatorname{Pf}(W^{\mathsf T} B_* W)
$$
counts the allowed completions modulo two. Indeed it is alternating and multilinear in the columns of $W$, by its expression as the sum over perfect pairings. For an unforced choice, expansion selects every subset of $s_x$ of the $s_x+1$ candidates once. All terms with repeated vectors vanish. For distinct selected vectors the Pfaffian counts pairings within components of $T$. Each even cardinality allows an odd number of pairings, while an odd cardinality allows none. This proves the claim. In particular odd parity requires $W$ to have independent columns, since the square of this Pfaffian is the determinant.

The columns of $W$ are the incidence vectors over $\mathbb F_2$ of edges of a graph on $U$ with an extra root, deleting the root row. This graph is obtained from $C$ by identifying all endpoints of $M$ with the root, and contracting one candidate edge at each unmarked vertex $x\in L$, namely the edge to $u_0$. Here “unmarked vertex” means a vertex not incident with $M$. The contracted edges form a forest. Consequently independence is equivalent to $C$ being a forest with at most one endpoint of $M$ in each component. Identifying two vertices in the same tree creates a cycle, whereas identifying vertices from distinct trees preserves acyclicity. This proves the cancellation in requirements 2 and 3. If $M$ is empty the extra root is isolated.

Assume henceforth that the three requirements hold. Let $S$ have one row for each unmarked component of $C$, equal to the indicator of its intersection with $U$. Every such component meets $U$, since each unmatched vertex of $L$ has at least one candidate. These rows are independent, and the column space of $W$ is $\ker S$, by the incidence matrix description. Thus the Pfaffian is nonzero exactly when the restriction of $B_*$ to $\ker S$ is nonsingular.

For completeness, degeneracy of this restriction means that there are $x\ne0$ with $Sx=0$ and some $z$ with $(I+P^{\mathsf T}P)x=S^{\mathsf T}z$. Setting $y=Px$ and eliminating $x=P^{\mathsf T}y+S^{\mathsf T}z$, this is equivalent to singularity of
$$
  \begin{pmatrix}
   I+PP^{\mathsf T}&PS^{\mathsf T}\\
   SP^{\mathsf T}&SS^{\mathsf T}
  \end{pmatrix}.
$$
In the reverse direction a nonzero kernel vector $(y,z)$ cannot give $x=0$, since then $y=0$ and independence of the rows of $S$ forces $z=0$. The displayed matrix is the reduced Laplacian of $K$ modulo two. Its determinant is the parity of the number of spanning trees by the matrix-tree theorem. This proves the refinement.
