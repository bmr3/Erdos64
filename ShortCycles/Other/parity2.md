# Matching polynomials and parity across cycle scales

Let $H=(V,E)$ be a finite simple undirected graph of maximum degree at most three. Write $n=|V|$ and $\beta=|E|-n+c(H)$ for its cycle rank, with $c(H)$ the number of connected components. A decycling collection is a family $X$ of vertex-disjoint cycles such that $H-V(X)$ is a forest. Allow the empty family if $H$ is a forest. A maximal collection is always decycling. All polynomial calculations below are over $\mathbb F_2$.

## An exact identity

For each simple cycle $C$ set
$$
  L_C(\mathbf z)=\sum_{M\text{ a matching in }C}\prod_{e\in M}z_e,
  \qquad D_C=1+L_C.
$$
Then
$$
 \sum_{X\text{ decycling}}\prod_{C\in X}D_C
 =
 \sum_{M\text{ a matching in }H}
       \#\{Y\in Z(H):M\subseteq Y\}\prod_{e\in M}z_e,                 \tag{1}
$$
where $Z(H)$ denotes the even edge sets of $H$. In particular every monomial on the left has degree at least $\beta$. For a nonempty cubic graph the entire polynomial vanishes.

Indeed both sides come from $\sum_{Y\in Z(H)}\prod_{C\subseteq Y} L_C$, since the nontrivial components of any $Y$ are vertex-disjoint cycles. Expanding $L_C=1+D_C$, the multiplicity of a selected collection $X$ is the number of even edge sets in $H-V(X)$, odd precisely for a forest. Expanding the original matching polynomials instead gives the right side. Deleting fewer than $\beta$ edges leaves a cycle, and toggling such a residual cycle pairs all even completions of $M$. In a cubic graph $\beta=n/2+c(H)$ exceeds every matching size.

## The power-of-two test

For uniform edge weight $x$, put $d(\ell)=2^{v_2(\ell)}$. Then
$$
 D_{C_\ell}(x)=
 \begin{cases}
  0,&\ell\text{ a power of two},\\
  x^{d(\ell)}+\text{higher terms},&\text{otherwise}.
 \end{cases}                                                    \tag{2}
$$
To verify this, take $B=\left(\begin{smallmatrix}1&x\\1&0\end{smallmatrix}\right)$. For $\ell\ge3$, $\mathrm{tr}(B^\ell)$ counts the cyclic binary strings with no two consecutive selected edges, by weighting a transition from zero to one by $x$. This is exactly $L_{C_\ell}(x)$. In characteristic two $\mathrm{tr}(B^{2j})=\mathrm{tr}(B^j)^2$. Now $\mathrm{tr}(B)=1$, whereas for any odd $j\ge3$ the coefficient of $x$ is $j\equiv1$. Repeated squaring proves (2). If $\ell$ is not a power of two, then $d(\ell)\le\ell/3$.

**Consequence.** If $H$ avoids all power-of-two cycles and the minimum cost
$$
  s=\min_{X\text{ decycling}} \sum_{C\in X}d(|C|)
$$
is strictly below $\beta$, the number of collections attaining this minimum is even. Indeed their parity is the coefficient of $x^s$ in (1). The bound $s\le n/3$ covers every nonempty cubic graph and many of its edge-deleted subgraphs.

## Prescribed edges and deletions

Let $M$ be any matching contained in some decycling collection. Minimize, over decycling collections containing every edge in $M$, the residual cost
$$
 s_M=\min_X\sum_{C\in X:\ E(C)\cap M=\varnothing} d(|C|).
$$
If $H$ avoids all power-of-two cycles and $|M|+s_M<\beta$, then **an even number of collections attain this minimum**. To see this take the coefficient of $\prod_{e\in M}z_e$ in (1), leaving all other variables free, then set the remaining variables equal to $x$. A cycle meeting $M$ contributes the ordinary matching polynomial of its residual paths after deleting the endpoints of its prescribed edges. This has constant term one. A cycle disjoint from $M$ contributes (2). The right side has no terms of degree below $\beta-|M|$.

In particular, if $G$ is a nonempty cubic counterexample, $H=G-B_0$ is obtained by deleting an arbitrary edge set, and
$$
                 6|B_0|+2|M|\le n,
$$
the even-multiplicity conclusion applies whenever the prescribed family is nonempty. Indeed $\beta\ge n/2+1-|B_0|$, while $|M|+s_M\le |M|+(n-2|M|)/3$. Thus one cannot isolate a unique optimum within this budget in a counterexample. The assertion holds for every matching without deletions.

## An edge-sensitive variant

For any positive integer $a$, put $d_a(\ell)=\min(a,d(\ell))$. Suppose $H$ has no power-of-two cycle. Let $s_a$ be the minimum sum of $d_a$ over a decycling collection. When $s_a<\beta$, in independent variables $y_e$ one has
$$
  \sum_{X:\, \mathrm{cost}_a(X)=s_a}
  \prod_{C\in X:\ d(|C|)\ge a}
  \left(\mathbf{1}_{d(|C|)=a}+\sum_{e\in C} y_e\right)=0 .       \tag{3}
$$
The sum ranges over decycling collections. Substitute $z_e=x+x^a y_e$ in (1). For each cycle the terms involving exactly one $y_e$ have lowest terms $x^a\sum_{e\in C}y_e$, since each singleton is a matching. Terms with two or more marks cost at least $2a$. Together with (2), extraction at $x^{s_a}$ gives (3). This argument also permits distinct positive prices $a_e$ per edge, taking the minimum of $d(|C|)$ and the prices on $C$, and including only the variables with that minimum price.

In particular the minimum of the capped cost cannot be unique whenever $s_a<\beta$, as each product in (3) is nonzero. If exactly two collections are optimal, unique factorization requires that their cycles of cost at least $a$ coincide, because the edge support of each nonconstant linear factor determines its cycle.

These statements give necessary conditions. Deleting an edge can turn a previously nondecycling collection into a decycling one. A greedy procedure that only removes old alternatives need not isolate an optimum.
