# How many short cycles must meet on one edge?

The notation, equation numbers and continuation below refer to `Walk/Proof.md`. This second result allows both odd and even short cycles.

**Claim.** Let $G$ be a finite nonempty simple graph with minimum degree at least three. If $G$ has no simple cycle of power-of-two length, there are an edge $e$ and an integer $3\le k\le31$ such that the number of distinct simple $k$-cycles through $e$ is strictly greater than $2^{k-21}$. A cycle is counted without orientation or starting point.

For example, at girth at least 29 this requires at least 257 cycles of length 29, 513 of length 30, or 1025 of length 31, all of the chosen length through one edge. The first proof separately requires a cycle of length 30 at this girth. The crowded edge need not be on that particular cycle. Below girth 21 the counting assertion is automatic.

In fact it suffices to assume girth at least 17 and the weighted bounds $S_k\le 2^{-20}$ for $17\le k\le31$ to force the same conclusion about seven lengths or an entire even interval as in Section 1 of the first proof. These hypotheses follow from the failure of the claimed obstruction. Indeed no cycle of length below 21 can then exist and the row sum for each specified first edge is at most $2^{k-21}2^{1-k}=2^{-20}$.

Assume these weighted hypotheses and that the seven powers in Section 1 are missing. Write $\eta=2^{-19}$. As before a cyclically nonbacktracking nonsimple closed walk has length at least 34. Removing the diagonal part at the root gives
$$
 R_k=0\ (k\le16),\qquad R_k\le\eta\ (17\le k\le31),\qquad R_{32}\le\eta/2
$$
by induction using $R_k\le S_k+R_{k-2}/2$ for $17\le k\le32$. No uniqueness of length-16 paths is assumed. We replace the use of this uniqueness and orthogonality as follows.

## Overlap estimate

For root test vectors $x$, (1) gives $\|X_s\|^2\le 2^{-s}+\eta$ for $0\le s\le16$. If $0\le t<s\le16$ are even then
$$
 \langle X_s,X_t\rangle\le 2\eta .
$$
For $t=0$ a shared oriented edge would mean a return after $s$ steps, which is impossible. For positive $t$ use $P^\top P=B^2$ and the entrywise inequality $B^2\le I/2+B$. Within a block of degree $d$ its diagonal entries are $1/(d-1)$ and its off-diagonals $(d-2)/(d-1)^2$. Thus
$$
 \langle X_s,X_t\rangle
 \le \tfrac12\langle X_{s-1},X_{t-1}\rangle + f_{s+t}(x).
$$
Iteration down to $t=0$ works also when the intermediate indices are odd, since the positive difference stays fixed and even. This proves the bound.

Consequently, for $w_h=2^{-h}$,
$$
 \left\|\sum_{h=0}^l w_h X_{16-2h}\right\|^2
 \le (l+1)2^{-16}
 + \eta\left(\sum_h w_h^2+4\sum_{h<j} w_hw_j\right)
 \le (l+1)2^{-16}+\eta\,\delta_l/4,
$$
where $\delta_1=13,\ \delta_2=20$ and $\delta_l=32$ for $3\le l\le8$. The parenthesis is $13/4$ or $77/16$ in the first two cases and at most $2(\sum_h w_h)^2\le8$ in general. In (2) replace $\sqrt{l+1}\,2^{-8}$ by the square root of this last upper bound including the main term.

## Signed interpolation with error terms

Equation (3) holds without change. Take $1\le j\le6$ with $u=X_{2j}-tx$, $b=15-2j$, $y=m-j$ as in Section 3. For $r\ge1$,
$$
 F_r(u)=F_{r+2j}(x)-2t F_{r+j}(x)+t^2F_r(x).
$$
Hence $F_b(u)\ge-2t\eta$, $F_1(u)\le\eta$, and $F_2(u)\ge0$. For the last inequality the only potentially negative term involves a return of length $2(2+j)\le16$. Also
$$
 Y_2(u)=X_{2j+2}-X_{2j}/2-tX_2+tx/2.
$$
The two positive cross terms involve $\langle X_{2j+2},x\rangle$ and $\langle X_{2j},X_2\rangle$. The first vanishes. In the second, a shared final edge for $j>1$ would give distinct simple paths of lengths $2j$ and two to its tail from the root. Their union contains a cycle of length at most $2j+2\le14$, impossible. For $j=1$ the cross term is at most $t/4$. Dropping negative cross terms and using $\|X_2\|^2\le1/4$ gives
$$
 \|Y_2(u)\|^2\le\tfrac12(2^{-2j}+t^2)+\tfrac54\eta+\mathbf1_{j=1}t/4,
 \qquad
 D_2(u)\le 2(2^{-2j}+t^2)+6\eta+\mathbf1_{j=1}t.
$$
Insert these bounds into (3). With $e=2^{2-y}(m+j-15)$ the replacement for (4) is
$$
 R_{2m}\le
 \sqrt{(R_{2y}+e)(R_{2(m+j)}+e(2^{-2j}+3\eta))}
 +\mathbf1_{j=1}e/4+2^{b-y}\eta .
$$
Indeed the additional term outside the square root comes from the lower bound on $F_b(u)$ after division by $2t$. For $j>6$, (5) is unchanged. Equations (6) and (7) use only the girth lower bound of 17 and the missing powers. For (7), $D_2(x)\le2$ still follows from the absence of returns of lengths two and four and $\langle x,X_2\rangle=0$.

## Certificate and conclusion

Use `Lean/CrowdChecks.lean` and `Lean/CrowdData.lean` in place of the first two table files. The simultaneous comparison in Section 5 still works. Each error above is a fixed nonnegative constant with scaling exponent zero. In particular the extra term outside the square root in the modified (4) preserves strictness. The table uses 2038 ordinary and 10 overlap column inequalities, besides the initial condition. There are 33 base entries including the placeholder, 2846 splits, 1211 interpolation inequalities, six collisions, and the single exceptional bound at 62.

The integer checks give the three ceilings 973461, 636826 and 416 in millionths. For the first two upper bounds in (8) we retain $1$ and $0.70$. Replace the third by $0.000418$. The exact final comparison is now
$$
 \alpha_\infty +0.000418+
 \frac{2}{M(1-u)}+\frac{2\cdot16K}{2^{48}}\frac{64}{63}<1.
$$
The ceiling of this left side in millionths is 999999. All other rate and propagation calculations in Section 7 are unchanged. The comparison is checked by `Congestion/confirm.py` with rational arithmetic. Survival again gives a contradiction. This proves the claim.

The same separation between the checked numerical inequalities and the written graph argument as in Section 8 applies. The relevant additional Lean theorem is `Crowd64.validated`.
