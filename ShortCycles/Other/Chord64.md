# Chords and long cycles in triangle expansions

## Theorem

Let H be a finite simple cubic graph. Form T(H) by replacing each vertex by a triangle, using each triangle vertex for one external edge. If T(H) has no simple cycle of length a power of two, then on **every** q-cycle of H more than q/25 vertices have their third edge leaving that cycle. Consequently

$$q<75|V(H)|/76.$$

In particular the Erdős–Gyárfás conjecture holds for the triangle expansion of every cubic graph with a cycle covering at least 75/76 of its vertices, including all Hamiltonian cubic graphs. There is no size bound.

In fact the chord estimate below holds for any simple subcubic H whose cycle lengths all belong to

$$D=\{n\ge 5: h<n<4h/3\text{ for some power of two }h\}.$$

Indeed this restriction is necessary for avoidance in T(H). A cycle of length n in H lifts independently through its triangles to every length between 2n and 3n, as in [Nowbandegani et al.](https://bibliotekanauki.pl/articles/30148697.pdf). If h is the largest power of two at most n, then n=h or 3n ≥ 4h gives a power of two in that interval. The argument below is combinatorial, with arithmetic checked by the included Python script. It has not been formalized in Lean.

## A bound on sets of distances

Write B(L) for the following upper bound on the size of a set of integers of diameter at most L all of whose positive pairwise differences d satisfy d+2 in D. Start at B(0)=1. If L+2 is not in D, put B(L)=B(L−1). Otherwise let h be the largest power of two at most L+2 and put

$$s=L-h+1,\qquad u=\lfloor(2h-1)/3\rfloor-2,\qquad z=2u-L.$$

Take

$$B(L)=\max\left(B(L-1),\ B(z)+\max_{0\le i\le s}\{B(i)+B(s-i)\}\right),$$

where B(z)=0 at negative indices. To prove this, the only case needing attention has exact diameter L. Translate its extremes to 0 and L. Every distance between two points is at least h−1 or at most u, by the gap between consecutive dyadic bands and the upper bound L. Comparison to both extremes places all points in the three intervals

$$[0,s],\quad[L-u,u],\quad[L-s,L].$$

The outer intervals are disjoint, and the middle is empty or disjoint from them, since s < h/3−1. Any two points in opposite outer intervals have distance at least L−2s = h−1−s > u, hence at least h−1. Thus the sum of the occupied diameters of the outer intervals is at most s. The middle interval has diameter z if present. This proves the bound by induction.

We will use the uniform estimate

$$B(L)\le \tfrac23\sqrt{L+1}+2. \tag{1}$$

The integer recurrence verifies this through L=8192. For larger L let b=s+2, so h+b=L+3. In the recurrence, the sum of the two square-root terms from the outer intervals is at most √(2b). If the middle is present, z+1 ≤ h/3−b. Cauchy–Schwarz gives

$$\left(\sqrt{2b}+\sqrt{h/3-b}\right)^2\le (2/4+1/3)(4b+3(h/3-b))=\tfrac56(L+3).$$

With no middle, the same bound on the square of the sum follows from 7b ≤ 5h. Now √(5(L+3)/6) ≤ (11/12)√(L+1) for L ≥ 239. In the inductive estimate its saving after multiplying by 2/3 is at least √(L+1)/18 > 4 when L > 8192. This pays for the two additional constants of 2 and proves (1).

## The short chords

Fix a cycle C in H of length q, with h the largest power of two at most q. Write s=q−h−1, so 0 ≤ s < h/3−1. The chords of C form a matching by subcubicity. For one chord, let d be the shorter separation of its ends around C. Both d+1 and q−d+1 are in D. If q−d+1 > h call the chord short. In this case its shorter arc contains d+1 vertices, and replacing the arc by the chord saves d−1 edges, with

$$3\le d-1\le s.$$

For any family of short chords with pairwise vertex-disjoint shorter arcs, the sum of their savings is at most s. Otherwise use a minimal prefix with sum greater than s. The sum is at most 2s, so simultaneously replacing the disjoint arcs gives a simple cycle of length at most h and at least q−2s > 2h/3. This is outside D.

The union U of the shorter arcs of **all** short chords has at most 10s/3 vertices. To see this, take an inclusion-minimal subfamily covering U. If a vertex of C is outside U, cut there and view these arcs as intervals. No three of the chosen intervals can share a point, since the ones with the leftmost and rightmost endpoints would cover a third one. They can be colored with two colors so intervals of one color are disjoint, by a greedy scan from left to right. In each color the number of vertices covered is at most 5s/3 since d+1 ≤ 5(d−1)/3 for d ≥ 4.

Here are details excluding U equal to the whole circle. This case requires h ≥ 16 since s < 3 for the smaller possible h. Each arc has at most s+2 < q/2 vertices, so a minimal cover has m ≥ 3 arcs. In cyclic order of their initial points, only neighboring arcs may meet. Indeed no arc contains another, and if two arcs meet, we may unwrap them on the line since their combined size is less than q. Every arc starting between their initial points is then contained in their union, contradicting minimality. For even m alternate the colors as above to get q ≤ 10s/3, impossible since q > 4s. For odd m each cyclic shift of a maximum alternating set of (m−1)/2 arcs is disjoint. Averaging shows that the total savings of the m arcs is at most 2ms/(m−1). For m ≥ 7 the total number of covered vertices is therefore at most (5/3)(7/3)s < 4s. For m=3 or m=5 use the exact relation d+1=(d−1)+2. The resulting bounds are respectively 3s+6 and 5s/2+10, both strictly below h+s+1=q since h ≥ 16 and s < h/3−1.

Every short chord uses two distinct vertices of U, giving at most ⌊5s/3⌋ short chords.

## The long chords

Set

$$p=q+1-\lfloor(2h-1)/3\rfloor,\qquad w=q-2p.$$

For a chord that is not short the longer of its two arc cycles has length at most ⌊(2h−1)/3⌋. Thus both separations around C are in [p,q−p]. If w < 0 there are no long chords.

Otherwise split C into two consecutive paths with ⌊q/2⌋ and ⌈q/2⌉ vertices. Rotate this split uniformly over q choices. A chord of shorter separation d crosses with probability 2d/q, since exactly 2d of the rotations put precisely one endpoint in the first path. Hence the expected number of crossing long chords is at least 2p/q times the number of long chords.

For any fixed split, label the vertices consecutively 0 through q−1, first path first. Write the crossing long chords as pairs (x,y), with x on the first path and y on the second, in order of increasing x. In a subsequence of increasing y every positive difference of the numbers x+y is the length of a cycle minus two. Indeed use those two chords and the two subpaths between their respective endpoints. Thus this subsequence has size at most B(q−2), since the combined span of the two paths is q−2. For a decreasing subsequence use x−y instead. Its span is at most w since p ≤ y−x ≤ q−p. This bounds its size by B(w). Labeling each term with the lengths of the longest increasing and decreasing subsequences ending there gives distinct label pairs. The number of crossing long chords is therefore at most B(q−2)B(w).

Averaging the splits bounds the total number of chords by

$$\left\lfloor\frac{5s}{3}\right\rfloor+
\left\lfloor\frac{qB(q-2)B(w)}{2p}\right\rfloor. \tag{2}$$

## Checking the constant

For 5 ≤ q < 8192 in D, the integer recurrence and (2) give strictly fewer than 12q/25 chords. The smallest fraction of vertices left over by this calculation is 7/152, at q=304.

For h ≥ 8192 put a=q/h−1, so 0 < a < 1/3. If w < 0 the short-chord bound alone suffices. Otherwise p > h(1/3+a)+1, w+1 < h(1/3−a), and 2/√h ≤ 1/45. By (1) it suffices to check

$$\left(\tfrac23\sqrt{1+a}+\tfrac1{45}\right)
\left(\tfrac23\sqrt{1/3-a}+\tfrac1{45}\right)
<
\left(\tfrac{24}{25}(1+a)-\tfrac{10}{3}a\right)\frac{1/3+a}{1+a}.$$

Indeed the left side bounds B(q−2)B(w)/h from above, and the right side is below (24q/25−10s/3)p/(qh). The supplied script divides [0,1/3] into 1000 intervals [v,u] of equal width. It upper-bounds the two square roots using 1+u and 1/3−v and rounds up to millionths by integer square root. It evaluates the decreasing first factor on the right at u, the numerator of the fraction at v, and the denominator at u. The exact rational gap is always greater than 0.004.

This proves that fewer than 12q/25 chords occur. Since they use fewer than 24q/25 vertices, more than q/25 vertices of C have no chord. In a cubic graph every such vertex sends an edge outside C. At most 3(|V(H)|−q) such edges are possible, proving the theorem.

## Reproduction

Run `python3 Chord64.py` with Python 3.8 or later. It uses only standard-library integers and fractions. It verifies the arithmetic parts of the written proof, with no search over graphs.
