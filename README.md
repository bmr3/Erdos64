# Erdős #64 · Power-of-two cycles at girth 31

**Bruno Márquez Rivera** · Revised 31 December 2026 · **VERIFIED as a partial result** by Erdős Problem a Day

[Paper](Manuscript/Girth31.pdf) · [arXiv source ZIP](Manuscript/Girth31-arXiv.zip) · [LaTeX](Manuscript/Girth31.tex) · [Lean statements](Girth31/Main31.lean) · [Reproduction guide](Girth31/README.md) · [Kernel log](Girth31/replay.log) · [GitHub Actions](https://github.com/bmr3/Erdos64/actions/runs/52426234197) · [External verification](#external-verification) · [FourPorts](FourPorts-guide.md)

The [Erdős–Gyárfás conjecture](https://www.erdosproblems.com/64) asks whether every finite nonempty simple graph of minimum degree at least three has a simple cycle of length $2^e$ for some integer $e\ge2$. **The unrestricted problem remains open.**

## Theorem and packing corollaries

Write $b=1+\lfloor\log_2 n\rfloor$ and let $q$ be the least power of two at least $20480b$. The [proof](ShortCycles/Window/Proof.md) and [Lean formalization](Girth31/Main31.lean) give the following result for finite nonempty simple graphs.

> Every $n$-vertex graph of minimum degree at least three and girth at least **31** has a power-of-two cycle of length **less than $40960b$**. The same conclusion holds at girth at least 29 if there is no 30-cycle.

The proof allows some vertices of degree below three. It suffices that $\sum_v\max(0,3-d_v)\le n/3000$. The length is at most $q<40960b$. There is no upper bound on the graph order or maximum degree. For the packing conclusions below we assume minimum degree at least three.

| Hypothesis | Conclusion at one common length |
| --- | --- |
| Girth at least 29 and no 30-cycle | More than $n/(491520000b)$ edge-disjoint cycles at one power of two below $40960b$ |
| No power-of-two cycle of length at most $q$ | More than $n/2430000$ edge-disjoint cycles of one non-power-of-two length in $\{3,\ldots,28,30\}$ |
| Same exclusion and girth at least 29 | More than $n/180000$ edge-disjoint 30-cycles |

In cubic graphs these packings are vertex-disjoint. The constants are explicit and conservative. For small graphs a positive lower bound below one guarantees only one cycle.

## Ma and the degree deficit

After Corollary 7.1 in [Section 7 of his preprint](https://arxiv.org/html/2612.42014v1#S7), Fuhong Ma asks whether some absolute constants $g_{\ast}$ and $\varepsilon>0$ suffice to force a power-of-two cycle under the two hypotheses

$$
g(G)\ge g_{\ast} \qquad\text{and}\qquad D(G)=\sum_v\max(0,3-d_v)\le \varepsilon n.
$$

**Theorem 1 gives $(g_{\ast},\varepsilon)=(31,1/3000)$.** At girth 31 or higher there is no 30-cycle, so the result follows directly from [the Lean theorem](Girth31/Main31.lean). The earlier girth-53 theorem of Van Outryve and Evin also answers the question, with $(53,1/1000)$. Girth31 reduces the sufficient girth and the upper bound on the length, while allowing less total deficit.

[Ma’s Theorem 1.2](https://arxiv.org/abs/2612.42014v1) gives every even length in $[t^9,t^{10}]$ for some $3g/10\le t\le\log n$ at sufficiently large girth $g$ and minimum degree at least three. That implies a power-of-two length below $2(\log n)^9$, with natural logarithms. Our bound is logarithmic in $n$ at an explicit girth threshold. We do not prove the interval conclusion.

## When the length bound matters

Write $B(n)=40960b$. The inequalities $q<B(n)\le2q$ make $q$ the largest power of two strictly below $B(n)$. Two different comparisons matter.

| Graph order | What changes |
| --- | --- |
| $819{,}200$ | $B(n)$ equals $n$. For $n<819{,}200$ we have $B(n)>n$. For $n>819{,}200$ we have $B(n)<n$. |
| $1{,}048{,}576=2^{20}$ | The bound first excludes a power of two that the graph order alone allows. Here $B(n)=860{,}160$ and $q=524{,}288$. |

For $n<2^{20}$ every power of two at most $n$ already lies below $B(n)$. In this range **Theorem 1 guarantees existence**. Indeed, $2^{b-1}$ is the largest power of two at most $n$, and $2^{b-1}/b$ is nondecreasing. For $b\le19$ we have $n<2^b<40960b$. At $b=20$ we have $2^{19}<40960b<2^{20}$, and for $b\ge21$ we have $2^{b-1}>40960b$.

## What changes relative to earlier work

The propagation argument comes from [Sophie Van Outryve and Evin, *Packing power-of-two cycles in graphs of girth at least 53*](https://github.com/Neverbornex/erdos64-cycle-lengths/tree/ac503569af883b49de8f28cb9f7a6839b3316286/high-girth), 16 December 2026. This comparison uses the bounds stated in their Theorems 1–2 and Corollary 3 and the corresponding statements in this repository.

| Quantity | Their result | Girth31 |
| --- | ---: | ---: |
| Sufficient girth without another cycle exclusion | 53 | 31 |
| Upper bound on the forced dyadic length | $1266205b$ | $40960b$ |
| Common dyadic length, edge-disjoint count greater than | $n/(5064820000b)$ | $n/(491520000b)$ |
| Common short length under the corresponding exclusion | At most 52, more than $n/2630000$ | At most 30, more than $n/2430000$ |
| Degree deficit allowed for existence | $n/1000$ | $n/3000$ |
| Formal coverage | Main statements in Lean | Theorem 1 and Corollaries 2–3 in Lean |

Their result tolerates a larger degree deficit and guarantees an exponent of at least 11. Our estimate allows smaller exponents. The explicit girth and length bounds are the main reasons to compare the two results. No priority claim is made.

The [Prixkuri / Nostos project, §4.5](https://github.com/Prixkuri/Erdos-64/blob/3d7dbb25bd097990361d79d4498d298ed2d31fc8/docs/chapters/girth.en.md) also gives a fixed girth threshold and a linear vertex-disjoint packing with absolute constants. [Ra Fangtang](https://hexagonmath.org/pdf/2612.07229v1) obtains an absolute threshold and an even-length interval in sufficiently large minimal cores. The interval conclusion is a different target. For the wider context see the [Erdős Problem a Day tracker](https://erdosproblemaday.com/problem/64).

## Proof idea

1. A weighted nonbacktracking walk records how much mass returns to a vertex. Signed differences of walks two steps apart constrain many even return lengths. At length 62, the argument keeps the same test vector throughout the comparison with the missing length 64. Its gap from the supremum cancels in the final inequality.
2. An exact table bounds the first 4096 returns. A simultaneous comparison handles circular dependencies in this table. The upstream propagation theorem extends those estimates up to a selected missing power of two.
3. Weight a simple path starting at $v$ by an extra factor $\sqrt{\max(1,d_v)}$. This controls the mass lost at a finite path cutoff even at high-degree vertices. A positive definite matrix then forces more degree deficit than the hypothesis permits.
4. Delete maximal edge-disjoint packings separately at each candidate length. The deficit estimate limits how cheaply those lengths can all be destroyed.

## Next conjecture · open

**Can the same logarithmic length bound be retained at girth six?** For every finite nonempty simple graph with minimum degree at least three and girth at least six, conjecture that a simple cycle of length $2^e<40960(1+\lfloor\log_2 n\rfloor)$ exists for some $e\ge2$.

This is a proposed research target. It is outside the scope of the Lean theorem. A counterexample to this target could still have a longer power-of-two cycle. The [packing and random-walk estimates](ShortCycles/Deficit/Proof.md) give ways to locate short cycles. They leave open how to connect such cycles into a simple route of the required length.

## External verification

**Erdős Problem a Day returned VERIFIED for submission `t2dm4h` as a partial result on [Problem 64](https://erdosproblemaday.com/problem/64).** The reviewers reported to the author that they rebuilt the proof from source and restated the girth-31 theorem, the girth-29 version and the packing statements in their own Mathlib file. A fresh kernel replay used only the three standard axioms. Their separate checker reproduced the counts and ceilings in Appendix A.

The [submission revision](https://github.com/bmr3/Erdos64/tree/748daed06f6c304668120b17c23439947f834501) preserves the proof and the original paper. This revision updates the exposition and leaves the Lean sources unchanged. The verdict covers the partial mathematical result. No human peer review is claimed.

## Reproduce Girth31

Use a fresh Linux x86-64 checkout with the [prerequisites](Girth31/README.md#clean-build). The script selects Lean 4.28.0 and the pinned Mathlib revision. It can install a project-local toolchain on a machine without Lean.

~~~bash
git clone https://github.com/bmr3/Erdos64.git
cd Erdos64
bash Girth31/reproduce.sh
git diff --exit-code HEAD --
~~~

The [proof revision](https://github.com/bmr3/Erdos64/tree/bc1abeedc9efcde108784b0957e0b3ee3cf7790d/Girth31) passed a [fresh GitHub Actions build](https://github.com/bmr3/Erdos64/actions/runs/52425228943). The run regenerated both tables, compiled 36 modules, rejected a test axiom and replayed 28,375 declarations for 15 targets in an empty kernel environment at trust level zero. The only axioms used were `propext`, `Classical.choice` and `Quot.sound`.

Start with `Girth31.main` and `Girth31.theorem1` in [Main31.lean](Girth31/Main31.lean). They use Mathlib's minimum degree, extended girth and simple cycles. The theorem `Girth31.literal` gives an explicit adjacency-matrix version. The [audit guide](Girth31/README.md) maps the paper to the proof and records the checks and their limits.

Run `bash Manuscript/build.sh` to typeset the paper with pdfLaTeX and create the source ZIP using Python 3. Both outputs go to `build/paper/`. The ZIP contains only the standalone TeX file, including the bibliography. The optional [ShortCycles checks](ShortCycles/README.md) cover earlier calculations and selected lemmas.

## Earlier work

[FourPorts](FourPorts-guide.md) proves the pentagon matching theorem with four occupied ports per pentagon. It has its own [Lean statements](FourPorts/Main.lean), [paper](FourPorts/Erdos64_FourPorts.pdf) and [original commit](https://github.com/bmr3/Erdos64/tree/68a162f8e303ce69307f6774a2f60221de2ca698). The root command `bash reproduce.sh` still runs FourPorts. That result and its review status are separate from this update.

## Attribution and status

Bruno Márquez Rivera directed the investigation. OpenAI assistants generated mathematical arguments, code, checks and exposition. Codex (GPT-6) developed the logarithmic extension, formalized the graph theorem and packings, and ran the checks. This repository credits the imported work separately.
