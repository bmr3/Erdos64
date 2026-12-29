# Erdős Problem a Day · #64 · Submission draft

## A logarithmic bound for power-of-two cycles at girth 31

Please consider the following partial result on the Erdős–Gyárfás conjecture. Write $b=1+\lfloor\log_2 n\rfloor$ and let $q$ be the least power of two at least $20480b$.

**Every finite nonempty simple graph on $n$ vertices with minimum degree at least three and girth at least 31 contains a simple cycle of length $2^e\le q<40960b$, with $e\ge2$.**

Theorem 1 allows girth at least 29 if there is no 30-cycle, and replaces the minimum-degree hypothesis by $\sum_v\max(0,3-d_v)\le n/3000$. The proof applies to arbitrary graph orders and maximum degrees.

The deficit estimate also gives common-length packings under minimum degree at least three. With girth at least 29 and no 30-cycle, more than $n/(12000q)$ edge-disjoint cycles have one common power-of-two length at most $q$. For any graph of minimum degree at least three with no power-of-two cycle of length at most $q$, some non-dyadic length in $\{3,\ldots,28,30\}$ occurs on more than $n/2430000$ edge-disjoint cycles. This second implication has no girth assumption. At girth at least 29 it forces more than $n/180000$ edge-disjoint 30-cycles.

The argument builds on [Sophie Van Outryve and Evin’s girth-53 proof](https://github.com/Neverbornex/erdos64-cycle-lengths/tree/ac503569af883b49de8f28cb9f7a6839b3316286/high-girth). It uses signed moments of nonbacktracking walks to bound the first 4096 returns, their propagation lemma, and a degree-weighted truncation of simple paths. The sufficient girth falls from 53 to 31 and the length coefficient from 1,266,205 to 40,960. The earlier theorem permits a larger degree deficit and guarantees an exponent of at least 11. I make no priority claim.

## Request for verification

Please check Theorem 1 and Corollaries 2–3 of the [paper](../Manuscript/Girth31.pdf). The [Lean statements](../Girth31/Main31.lean) use Mathlib's simple graphs and cycles. The theorem `Girth31.literal` states the girth-31 result directly for a Boolean adjacency matrix. The unrestricted conjecture and the proposed girth-six bound remain open here. FourPorts and the earlier exploratory notes are outside this request.

To replay the [exact proof revision](https://github.com/bmr3/Erdos64/tree/bc1abeedc9efcde108784b0957e0b3ee3cf7790d/Girth31), use the [Linux prerequisites](../Girth31/README.md#clean-build) and run

~~~bash
git clone https://github.com/bmr3/Erdos64.git
cd Erdos64
git checkout --detach bc1abeedc9efcde108784b0957e0b3ee3cf7790d
bash Girth31/reproduce.sh
git diff --exit-code HEAD --
~~~

The [recorded run](../Girth31/replay.log) and [GitHub Actions](https://github.com/bmr3/Erdos64/actions/runs/52425228943) cover all 15 targets. The kernel replays their dependencies at trust level zero with only `propext`, `Classical.choice` and `Quot.sound`. The numerical search is outside the proof.

Bruno Márquez Rivera directed this work. OpenAI assistants generated mathematical arguments, code, formal proofs and exposition. Codex (GPT-6) developed the logarithmic extension, completed the Lean proof and ran the reproducibility checks. No independent human review is claimed.
