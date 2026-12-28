# How many links can two paths share?

This follows from the recurrence in Chord64.md. Assume H is finite and subcubic, with every cycle length in the set D used there. Let n denote its order.

**Proposition.** A matching joining two vertex-disjoint paths with m vertices in total contains at most

$$ (21/20)^2 m^{14/15} $$

edges. In particular, if H is cubic, every spanning 2-factor consisting of k cycles satisfies

$$ 56^{15} k^{16}> 2n . $$

For a spanning factor this is independent of the cycle lengths. Thus in a putative sequence of cubic bases of unbounded order whose triangle expansions avoid every power of two, the minimum number of cycles in any spanning 2-factor must diverge.

## Proof

Put p=7/15. The distance-set bound of Chord64.md satisfies

$$ B(L) \le (21/20)(L+1)^p .$$

For 0 ≤ L ≤ 127 its only increases, including its initial value, are (L,B(L)) = (0,1), (3,2), (15,3), (31,4), (34,5), (69,6), (127,7), which satisfy this estimate by taking fifteenth powers.

Apply induction and the earlier recurrence for L ≥ 128. Use its notation h,s,z and b=s+2. The two outer contributions after removing the constant 21/20 amount to at most $2^{1-p}b^p$ by concavity. If z < 0, then $2^{1-p}b^p\le h^p\le (L+1)^p$ since b < h/3+1 and h ≥ 128. For the first inequality, raise it to the fifteenth power and use $2^8(1/3+1/128)^7<1$.

Otherwise write $c=h/3-b\ge z+1$. The sum is at most

$$ 2^{1-p} b^p+c^p
 \le \left(2\cdot4^{-7/8}+3^{-7/8}\right)^{8/15}(4b+3c)^p
 \le (L+1)^p . $$

The first inequality is Hölder's inequality. For the second, $4b+3c=L+3$, the two constants inside the parentheses are below 595/1000 and 383/1000, respectively, and $(978/1000)^8(130/128)^7<1$. All these comparisons reduce to integer powers.

Order matching edges by their first endpoints along one path, indexing each path from zero. In a subsequence with increasing second endpoints, every positive difference of the coordinate sums is two less than a cycle length. The two matching edges and intervening path segments make that cycle. For decreasing second endpoints use the coordinate differences instead. Both coordinate sets have diameter at most m−2. Thus both kinds of subsequence have length at most B(m−2). The distinct pairs of increasing and decreasing subsequence lengths ending at each edge give the asserted matching bound.

Suppose now H is cubic and its 2-factor has k cycles of sizes $q_1,\ldots,q_k$. By Chord64.md there are more than n/50 edges between different cycles, ruling out k=1. The edges between a fixed pair form a matching. Deleting one ring edge on each side gives two paths on all those vertices. Sum the matching bound over pairs. Since $\sum_{i<j}(q_i+q_j)=(k-1)n$, concavity gives

$$ n/50 < (21/20)^2 \binom{k}{2}^{1/15}((k-1)n)^{14/15}
 < (21/20)^2 2^{-1/15}k^{16/15}n^{14/15}. $$

Rearrange and use $50(21/20)^2<56$. This proves the result.
