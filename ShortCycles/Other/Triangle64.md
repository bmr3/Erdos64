# A restriction on counterexamples formed by triangle expansion

## Statement

Let H be a finite nonempty simple cubic graph having a spanning 2-factor whose cycles each have length at most 64. Replace each vertex by a triangle and link distinct ports for its three incident edges, retaining one external edge per original edge. The resulting graph contains a simple cycle of power-of-two length.

There is no upper bound on the number of vertices. Chords of the factor cycles and parallel links between two factor cycles are permitted. In particular, for a bridgeless cubic graph that fails the conclusion, a 2-factor exists by Petersen's theorem, and every 2-factor must contain at least one cycle of length at least 65.

This is an elementary proof with a finite check using ordinary Python integers. It has not been checked in Lean. In the mixed setting where some external edges are replaced by vertex identifications the proof does not apply. It uses the triangle lifting observation of Nowbandegani et al. and the idea of routing a path between blocks with one exceptional closing turn, as in the work of Davis and Codex on short-cycle turn-cores.

## Reduction to avoiding intervals

A simple cycle of length n in H gives cycles of all lengths from 2n through 3n in its triangle expansion. Each triangle offers two independent choices for the internal arc. Thus if the conclusion fails every cycle length n in H belongs to

$$D=\bigcup_{h\in\{4,8,16,\ldots\}} (h,4h/3)\cap\mathbb Z.$$

Indeed if h is the largest power of two at most n, equality n=h gives 2n, while 3n ≥ 4h gives 4h. In particular every factor cycle, called a block below, has order in

$$Q=\{5,9,10,17,18,19,20,21,33,34,35,36,37,38,39,40,41,42\}.$$

The edges off the factor form a perfect matching. Each such edge is either a chord of one block or an external link to a different block.

## Forward passages and exceptional closing turns

Enter a block at a port and take a simple path inside the block, allowing chords, to another port with an external link. Count the vertices on this path, so the count equals its number of edges plus one for a link. A forward passage has a pair (x,y) if the same ports support counts x and y, with x < y. A strong passage uses a pair in S. A weak move offers **two distinct exit ports**, both supporting the very same pair in W. It will also satisfy a compatibility test described below.

$$\begin{split}
S=\{&(2,8),(3,9),(4,10),(5,11),(6,12),(12,23),(13,23),(13,24),\\
    &(14,24),(14,25),(15,25),(15,26),(16,25),(16,26),(16,27),(17,27)\},\\
W=\{&(2,5),(4,7),(7,12),(7,13),(8,13),(8,14),(9,14)\}.
\end{split}$$

Weak moves will only be used in blocks of order below 33.

Suppose a route closes at a previously visited block of order r, with all its intermediate blocks distinct. Let e be the directed distance along that block's ring from the original exit to the returning port. The two ports are distinct since an external link is in a matching, and an immediate reversal is disallowed by the distinct exit rule. The resulting simple cycles in H have all lengths

$$u+c,\qquad u\in\{x_1,y_1\}+\cdots+\{x_t,y_t\},\qquad c\in\{1+e,1+r-e\}.$$

Here t ≥ 1 counts the intermediate blocks. The choices are independent because the blocks are disjoint.

For every pair in S or W we have 3y−4x ≥ 5. Also, if n ≥ x and both n and n+y−x belong to D then they lie in the same interval of D. For n > 2(y−x) this follows from the ratio of at least 3/2 between separate intervals. The smaller values of n are checked in the script. Fix the smaller closing count c ≤ 22. Changing one choice at a time now shows that all lengths at this c lie in a single interval of D. Therefore

$$5t\le\sum_{i=1}^t (3y_i-4x_i) < c \le 22.$$

In particular t ≤ 4. The script enumerates the possible multisets of at most four pairs and all closing orders r in Q. It retains the set E of all directed distances e that allow every one of the displayed lengths to belong to D. Exactly 14 choices of multiset and closing order have E nonempty. In every case r ≥ 33 and every pair in the multiset belongs to W.

## The two-exit test

For a proposed weak move in a block of order q, let a < b be the exit port indices on its ring, numbered starting at the incoming port 0. For every retained case containing the proposed pair, and all i < j in that case's E, require that at least one of the four numbers

$$2+k+z,\qquad k\in\{b-a,q-b+a\},\qquad z\in\{j-i,r-j+i\}$$

is outside D. These four cycles would use just the two links joining these exits to the two positions i and j on the closing block, with both choices of ring arcs there and here.

## Checking every chord placement

With a designated arrival port 0, exclude chords there. For every block order in Q, the supplied script verifies that there is a strong passage or a weak move passing the two-exit test. It starts from the bare ring. At each stage it proposes suitable exits among unused ports, using simple paths in the ring and the chords found so far. If all proposed exits are external, those same paths remain valid with any extra chords. Otherwise branch on each proposed exit and each possible unused port that could be its chord partner. Discard a branch when an existing path between the endpoints gives, on adding this chord, a cycle outside D. The number of vertices of the path equals that cycle length. Every other such chord is explored, and the recursion terminates because it consumes two unused ports. Thus 169 visited states suffice. The algorithm enumerates obstruction branches, not all chord sets.

At least one external link exists. Otherwise remove the chord at a chosen port 0 temporarily. The only other unused port is its mate, ruling out a weak move. A strong pair to the mate is also impossible, because restoring the chord would close both paths and no strong pair has both entries in D. The script checks this last finite condition as well.

## Finishing the proof

Start from any external link and keep the visited blocks distinct. A strong passage cannot close at an earlier block by the enumeration, so it extends the path. For a weak move, if both exits led back to earlier blocks, each closing block would have order at least 33 and all intermediate blocks would have order below 33. Thus both links would lead to the very same block, the most recent large one. The intermediate pairs agree, including the final one since both exits support the same pair. Their two distinct closing positions belong to that case's E. The two-exit test gives a cycle outside D, a contradiction. At least one exit extends the path in this case as well. Finiteness rules out indefinite extension.

## Reproduction and sources

Run `python3 triangle64.py`. No third-party dependencies are needed.

* [Nowbandegani et al., On the Erdős–Gyárfás conjecture in claw-free graphs](https://bibliotekanauki.pl/articles/30148697.pdf)
* [Davis and Codex, Erdős–Gyárfás for mixed triangle blow-ups over short-cycle turn-cores](https://itsdavis.com/solved-conjectures/results/erdos-gyarfas-mixed-cycle-double-covers/pentagon-turn-cores/)
* [Davis and Codex, Long quotient cycles in bounded-block turn systems](https://itsdavis.com/solved-conjectures/results/erdos-gyarfas-mixed-cycle-double-covers/bounded-blocks/)
