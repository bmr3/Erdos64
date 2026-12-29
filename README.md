# Erdős #64 · Power-of-two cycles at girth 31

**Bruno Márquez Rivera** · Research update, 28 December 2026 · AI-assisted partial result for review

[Paper](Manuscript/Girth31.pdf) · [LaTeX](Manuscript/Girth31.tex) · [Lean statements](Girth31/Main31.lean) · [Reproduction guide](Girth31/README.md) · [Kernel log](Girth31/replay.log) · [GitHub Actions](https://github.com/bmr3/Erdos64/actions/runs/52425228943) · [Submission draft](ShortCycles/SUBMISSION.md) · [FourPorts](FourPorts-guide.md)

The [Erdős–Gyárfás conjecture](https://www.erdosproblems.com/64) asks whether every finite nonempty simple graph of minimum degree at least three has a simple cycle of length $2^e$ for some integer $e\ge2$. **The unrestricted problem remains open.**

## Theorem and packing corollaries

Let $b=1+\lfloor\log_2 n\rfloor$. Let $q$ be the least power of two at least $20480b$. The [proof](ShortCycles/Window/Proof.md) and [Lean formalization](Girth31/Main31.lean) give the following result for finite nonempty simple graphs.

> Every $n$-vertex graph of minimum degree at least three and girth at least **31** has a power-of-two cycle of length **less than $40960b$**. The same conclusion holds at girth at least 29 if there is no 30-cycle.

The proof allows some vertices of degree below three. It suffices that $\sum_v\max(0,3-d_v)\le n/3000$. The length is at most $q<40960b$. There is no upper bound on the graph order or maximum degree. For the packing conclusions below we assume minimum degree at least three.

| Hypothesis | Conclusion at one common length |
| --- | --- |
| Girth at least 29 and no 30-cycle | More than $n/(491520000b)$ edge-disjoint cycles at one power of two below $40960b$ |
| No power-of-two cycle of length at most $q$ | More than $n/2430000$ edge-disjoint cycles of one non-power-of-two length in $\{3,\ldots,28,30\}$ |
| Same exclusion and girth at least 29 | More than $n/180000$ edge-disjoint 30-cycles |

In cubic graphs these packings are vertex-disjoint. The constants are explicit and conservative. For small graphs a positive lower bound below one guarantees only one cycle.

## What changes relative to earlier work

The closest comparison is [Sophie Van Outryve and Evin, *Packing power-of-two cycles in graphs of girth at least 53*](https://github.com/Neverbornex/erdos64-cycle-lengths/tree/ac503569af883b49de8f28cb9f7a6839b3316286/high-girth), 16 December 2026. Their propagation argument is an essential input. This comparison uses the bounds stated in their Theorems 1–2 and Corollary 3 and the corresponding statements in this repository.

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

Run `bash Manuscript/build.sh` to typeset the paper with pdfLaTeX. The optional [ShortCycles checks](ShortCycles/README.md) cover earlier calculations and selected lemmas.

## Earlier work

[FourPorts](FourPorts-guide.md) proves the pentagon matching theorem with four occupied ports per pentagon. It has its own [Lean statements](FourPorts/Main.lean), [paper](FourPorts/Erdos64_FourPorts.pdf) and [original commit](https://github.com/bmr3/Erdos64/tree/68a162f8e303ce69307f6774a2f60221de2ca698). The root command `bash reproduce.sh` still runs FourPorts. That result and its review status are separate from this update.

## Attribution and status

Bruno Márquez Rivera directed the investigation. OpenAI assistants generated mathematical arguments, code, checks and exposition. Codex (GPT-6) developed the logarithmic extension, formalized the graph theorem and packings, and ran the checks. This repository credits the imported work separately. The new results await independent review. No external verdict or human peer review is claimed here.
