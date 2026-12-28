# Erdős #64 · Power-of-two cycles at girth 31

**Bruno Márquez Rivera** · Research update, 28 December 2026 · AI-assisted partial result for review

[Paper](Manuscript/Girth31.pdf) · [LaTeX](Manuscript/Girth31.tex) · [Main proof](ShortCycles/Window/Proof.md) · [Reproduction guide](ShortCycles/README.md) · [Kernel log](ShortCycles/Lean/replay.log) · [Submission summary](ShortCycles/SUBMISSION.md) · [FourPorts](FourPorts-guide.md)

The [Erdős–Gyárfás conjecture](https://www.erdosproblems.com/64) asks whether every finite nonempty simple graph of minimum degree at least three has a simple cycle of length $2^e$ for some integer $e\ge2$. **The unrestricted problem remains open.**

## The result to check

Let $b=1+\lfloor\log_2 n\rfloor$. The [new proof](ShortCycles/Window/Proof.md) gives the following claim.

> Every $n$-vertex graph of minimum degree at least three and girth at least **31** has a power-of-two cycle of length **less than $40960b$**. The same conclusion holds at girth at least 29 if there is no 30-cycle.

The proof allows some vertices of degree below three. It suffices that $\sum_v\max(0,3-d_v)\le n/3000$. There is no bound on $n$ or the maximum degree. For the packing conclusions below we assume minimum degree at least three.

| Hypothesis | Conclusion at one common length |
| --- | --- |
| Girth at least 29 and no 30-cycle | More than $n/(491520000b)$ edge-disjoint cycles at one power of two below $40960b$ |
| No power-of-two cycle below $40960b$ | More than $n/2430000$ edge-disjoint cycles of one non-power-of-two length in $\{3,\ldots,28,30\}$ |
| Same exclusion and girth at least 29 | More than $n/180000$ edge-disjoint 30-cycles |

In cubic graphs these packings are vertex-disjoint. The constants are explicit and conservative. For small graphs a positive lower bound below one guarantees only one cycle.

## What changes relative to earlier work

The closest comparison is [Sophie Van Outryve and Evin, *Packing power-of-two cycles in graphs of girth at least 53*](https://github.com/Neverbornex/erdos64-cycle-lengths/tree/ac503569af883b49de8f28cb9f7a6839b3316286/high-girth), 16 December 2026. Their propagation argument is an essential input. This comparison uses the bounds stated in their Theorems 1–2 and Corollary 3 and the corresponding statements in this repository.

| Quantity | Their result | This working proof |
| --- | ---: | ---: |
| Sufficient girth without another cycle exclusion | 53 | 31 |
| Upper bound on the forced dyadic length | $1266205b$ | $40960b$ |
| Common dyadic length, edge-disjoint count greater than | $n/(5064820000b)$ | $n/(491520000b)$ |
| Common short length under the corresponding exclusion | At most 52, more than $n/2630000$ | At most 30, more than $n/2430000$ |
| Degree deficit allowed for existence | $n/1000$ | $n/3000$ |
| Formal coverage | Main statements in Lean | Selected lemmas and numerical certificates in Lean, graph proof written |

Their result tolerates a larger degree deficit and guarantees an exponent of at least 11. Our estimate allows smaller exponents. The explicit girth and length bounds are the main reasons to compare the two results. No priority claim is made.

The [Prixkuri / Nostos project, §4.5](https://github.com/Prixkuri/Erdos-64/blob/3d7dbb25bd097990361d79d4498d298ed2d31fc8/docs/chapters/girth.en.md) also gives a fixed girth threshold and a linear vertex-disjoint packing with absolute constants. [Ra Fangtang](https://hexagonmath.org/pdf/2612.07229v1) obtains an absolute threshold and an even-length interval in sufficiently large minimal cores. The interval conclusion is a different target. For the wider context see the [Erdős Problem a Day tracker](https://erdosproblemaday.com/problem/64).

## Proof idea

1. A weighted nonbacktracking walk records how much mass returns to a vertex. Signed differences of walks two steps apart constrain many even return lengths. At length 62 the proof fixes a vector maximizing the return before using the missing length 64. This avoids assuming cancellation at two different roots.
2. An exact table bounds the first 4096 returns. A simultaneous comparison handles circular dependencies in this table. The upstream propagation theorem extends those estimates up to a selected missing power of two.
3. Weight a simple path starting at $v$ by an extra factor $\sqrt{\max(1,d_v)}$. This controls the mass lost at a finite path cutoff even at high-degree vertices. A positive definite matrix then forces more degree deficit than the hypothesis permits.
4. Delete maximal edge-disjoint packings separately at each candidate length. The deficit estimate limits how cheaply those lengths can all be destroyed.

## Next conjecture · open

**Can the same logarithmic length bound be retained at girth six?** For every finite nonempty simple graph with minimum degree at least three and girth at least six, conjecture that a simple cycle of length $2^e<40960(1+\lfloor\log_2 n\rfloor)$ exists for some $e\ge2$.

This is a proposed research target. It is outside the submitted claim. A counterexample to this target could still have a longer power-of-two cycle. The [packing and random-walk estimates](ShortCycles/Deficit/Proof.md) give ways to locate short cycles. They leave open how to connect such cycles into a simple route of the required length.

## Reproduce the new work

Use Python 3.10+, Bash, GNU coreutils and Lean 4.28.0 with Std. With `elan` installed, the pinned toolchain can be selected from the Lean directory.

~~~bash
git clone https://github.com/bmr3/Erdos64.git
cd Erdos64
bash ShortCycles/reproduce.sh
~~~

For an offline replay supply the [pinned upstream source](https://github.com/Neverbornex/erdos64-cycle-lengths/blob/ac503569af883b49de8f28cb9f7a6839b3316286/high-girth/GirthExistence.lean) as the single argument. Its checksum is enforced. The [guide](ShortCycles/README.md) separates the exact checks, kernel replay and steps requiring mathematical review.

To rebuild the paper, run `pdflatex Girth31.tex` twice in `Manuscript/` with Latin Modern, AMS, geometry and hyperref installed.

## Earlier work

[FourPorts](FourPorts-guide.md) proves the pentagon matching theorem with four occupied ports per pentagon. It has its own [Lean statements](FourPorts/Main.lean), [paper](FourPorts/Erdos64_FourPorts.pdf) and [original commit](https://github.com/bmr3/Erdos64/tree/68a162f8e303ce69307f6774a2f60221de2ca698). The root command `bash reproduce.sh` still runs FourPorts. That result and its review status are separate from this update.

## Attribution and status

Bruno Márquez Rivera directed the investigation. OpenAI assistants generated mathematical arguments, code, checks and exposition. Codex (GPT-6) prepared this revision, extended the argument to a logarithmic cutoff and ran the checks. This repository credits the imported work separately. The new results await independent review. No external verdict or human peer review is claimed here.
