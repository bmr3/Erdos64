# Replaying the Girth31 proof

[Public statements](Main31.lean) · [Assembly](Chain31.lean) · [Manuscript](../Manuscript/Girth31.pdf) · [Full build log](replay.log) · [GitHub Actions](https://github.com/bmr3/Erdos64/actions/workflows/girth31.yml)

The proof is for finite, nonempty, simple, undirected graphs. It covers Theorem 1 and Corollaries 2 and 3 in the manuscript. The unrestricted Erdős–Gyárfás problem and the girth-six question remain open here.

## Clean build

Use Linux x86-64 with Bash, Python 3.10 or newer, Git, curl, CA certificates, GNU coreutils, awk, sed, grep, tar, gzip, zstd and a C toolchain. The first run requires network access to GitHub, Lean releases and the official Mathlib cache. No Python packages are required. Use a fresh directory.

~~~bash
git clone https://github.com/bmr3/Erdos64.git
cd Erdos64
git checkout --detach bc1abeedc9efcde108784b0957e0b3ee3cf7790d
bash Girth31/reproduce.sh
git diff --exit-code HEAD --
~~~

The checkout line selects the exact proof revision. Omit it to use the current documentation and the same proof on main. The root script runs the earlier FourPorts project.

The last line of a successful proof run is **PASS Girth31 graph theorem and packing corollaries**. Check for exit status zero. The first build can take several minutes and needs several GB of disk. Set GIRTH_JOBS=1 to serialize compilation on a machine with limited memory. The default is two concurrent modules and two Lean threads per process. Kernel replay runs separately after compilation.

[environment.sh](environment.sh) selects Lean 4.28.0. If Lean is absent it installs elan 4.5.0 and the toolchain under the repository's ignored .lake directory. An existing elan installation uses the [toolchain pin](lean-toolchain). An incompatible standalone Lean on PATH will stop the run. The script checks out [Mathlib 8f9d9cf](https://github.com/leanprover-community/mathlib4/tree/8f9d9cff6bd728b17a24e163c9402775d9e6a365) with its own locked dependencies. It fetches the official artifacts for just the imported modules, falling back to a source build if needed.

The optional first argument is the path to an already downloaded, unmodified [GirthExistence.lean](https://github.com/Neverbornex/erdos64-cycle-lengths/blob/ac503569af883b49de8f28cb9f7a6839b3316286/high-girth/GirthExistence.lean). To reuse a prepared Mathlib directory, set MATHLIB_DIR to its absolute path. That option skips dependency preparation. The Git revision and tracked-file check remain in force. The actual proof modules are always rebuilt in an empty temporary directory.

## What the audit checks

1. Check the [proof manifest](SHA256SUMS) and the [archive manifest](../ShortCycles/SHA256SUMS). Recompute the window inequalities with rational arithmetic and regenerate the Lean data files byte for byte. The search that proposed the columns is outside the trusted proof.
2. Verify the upstream source against SHA-256 and change two renamed integer lemmas for Lean 4.28.0. Verify the resulting Base.lean against a second hash. The source comes from the [girth-53 project of Sophie Van Outryve and Evin](https://github.com/Neverbornex/erdos64-cycle-lengths/tree/ac503569af883b49de8f28cb9f7a6839b3316286/high-girth). In particular, the propagation lemma is proved upstream. The proof never assumes the girth-53 conclusion for a graph of smaller girth.
3. [build.py](build.py) compiles the local modules in dependency order. Warnings are errors in the project modules. The original upstream file is compiled separately with its compatibility changes. The two essential integer certificates are [Check64.validated](../ShortCycles/Lean/Data.lean) and [Check64.opening](../ShortCycles/Lean/WindowData.lean). They use kernel reduction. The Python process never supplies an axiom.
4. A negative control proves a dummy statement from a planted extra axiom, in a separate module. The audit must reject it specifically because of that axiom. The dummy module is never imported by the proof.
5. [KernelAudit.lean](../ShortCycles/Lean/KernelAudit.lean) traverses the transitive dependencies of each named theorem, including its type. It rejects unsafe and partial declarations and permits only **propext**, **Classical.choice** and **Quot.sound** as axioms. It replays the union of the dependencies in an empty Lean environment at trust level zero, then compares the target types and proof terms. This covers dependencies used from Mathlib and the upstream proof as well. It uses Lean's own kernel again. The independent task for a reviewer is to check the intended mathematical statement and the trust boundary.

## External verification

Erdős Problem a Day reported **VERIFIED as a partial result** for submission `t2dm4h` in correspondence with the author. The reviewers rebuilt the Lean proof, independently restated the main and packing theorems in Mathlib, ran a fresh kernel replay with only the three standard axioms, and reproduced the Appendix A counts and ceilings with their own checker. Their review is separate from the project runs below. See the [verification note](../README.md#external-verification).

## Audit record

The [GitHub Actions run](https://github.com/bmr3/Erdos64/actions/runs/52425228943) on Ubuntu 24.04 installed Lean, prepared Mathlib, verified the upstream file and the generated tables, compiled 36 modules, rejected the negative control and replayed **28,375 distinct declarations for 15 targets**. The [second run](replay.log) used a separate fresh GitHub checkout with the toolchain and Mathlib prepared beforehand. Both reported the same closure size and passed the clean-tree check. The per-target counts overlap.

Three points matter when comparing the paper and the formal proof.

* **Length 62.** Appendix A keeps the same probe through the telescoping sum. The term measuring the gap from the supremum cancels after taking the supremum. The argument works even if no normalized integer probe attains it.
* **Final block.** Section 4 now includes the factor of two in the contribution $2q/(2m_i)=q/m_i\le 2T_{i+1}/m_i$ to $L$. The previous prose omitted that factor. The series in (3), the checked estimates and the theorem bounds are unchanged.
* **Deletion.** The loss of degree is at most twice the number of deleted edges. At the short lengths the sum is 405 because 29 is permitted and 4, 8 and 16 are already missing. The cost bounds use a maximum over lengths. Only the family at the selected length must be disjoint.

The proof does not rely on `sorryAx`, `Lean.trustCompiler` or `Lean.ofReduceBool`. Kernel replay checks the formal statements. The prose, attribution, choice of formal definitions and any claim of novelty still merit external review.

## What the statements mean

Let b be the bit length of n. The function [cap](Packing31.lean) selects the least power of two q at least 20480 b. The lemmas cap_ge, cap_least and cap_lt verify the cutoff and the strict bound q < 40960 b. All target names below are in the Girth31 namespace.

| Target | Statement to inspect |
| --- | --- |
| main | Minimum degree at least 3 and extended girth at least 31 force an actual Mathlib simple cycle of length 2^e below 40960 b, with e ≥ 2. |
| literal | Same result over a Boolean adjacency matrix. The conclusion specifies distinct vertices, every adjacency and the closing edge. |
| theorem1, robust | Girth at least 29, no 30-cycle, and degree deficit at most n/3000 suffice for a dyadic cycle of length at most q. Natural subtraction counts exactly the positive deficit. |
| commonPower, corollary2, packingLog | More than n/(12000 q) edge-disjoint cycles at one dyadic length under the minimum-degree and short-cycle assumptions. The logarithmic form gives more than n/(491520000 b). |
| commonShort, corollary3 | Under minimum degree three and no dyadic cycle through q, more than n/2430000 edge-disjoint cycles at one non-dyadic length from 3 through 28 or 30. |
| commonThirty, forced30 | With the same exclusion and girth at least 29, more than n/180000 edge-disjoint 30-cycles. |
| Packing.vertexDisjoint | At maximum degree three, edge-disjoint cycles have disjoint vertex sets. |

The [Mathlib bridge](SimpleGraph31.lean) proves equivalences for cycles, vertex degrees, girth and deficit. The [family predicate](MathlibPacking31.lean) uses pairwise disjoint sets of undirected edges. The length is chosen outside the family quantifier. Every member is a closed walk satisfying IsCycle. In subcubic graphs their supports are pairwise disjoint. The hypotheses do not restrict the graph order, maximum degree, connectivity or planarity.

## Relation to Ma’s question and the cutoff

The degree-deficit result answers [Ma’s Section 7 question](https://arxiv.org/html/2612.42014v1#S7) with $(g_{\ast},\varepsilon)=(31,1/3000)$. Girth at least 31 discharges both short-cycle hypotheses of `Girth31.theorem1`. The earlier girth-53 proof gives $(53,1/1000)$. See the [comparison](../README.md#ma-and-the-degree-deficit) for the tradeoff.

The strict upper bound $40960b$ equals $n$ at $819{,}200$. It first excludes an otherwise admissible power of two at $n=2^{20}=1{,}048{,}576$, where the cap is $524{,}288$. The [cutoff calculation](../README.md#when-the-length-bound-matters) concerns the existence theorem. The packing bounds are separate conclusions.

## Proof map

| Step | Main sources |
| --- | --- |
| Short even returns, unique continuations and repeated vertices | [Paths31](Paths31.lean), [Collision31](Collision31.lean), [CollisionReal31](CollisionReal31.lean) |
| Integer and real arc operators, normalized probes and suprema | [Edges31](Edges31.lean), [Operator31](Operator31.lean), [Root31](Root31.lean), [Radius31](Radius31.lean) |
| Signed moments, interpolation, length 62 and simultaneous comparison | [Moments31](Moments31.lean), [Signed31](Signed31.lean), [OrbitBounds31](OrbitBounds31.lean), [WalkTable31](WalkTable31.lean), [Comparison31](Comparison31.lean) |
| Exact initial bounds and propagation to the final cutoff | [Budget31](Budget31.lean), [Opening31](Opening31.lean), [Rate31](Rate31.lean), [Blocks31](Blocks31.lean), [Window31](Window31.lean) |
| Last-edge recurrence and the two errors | [Trails31](Trails31.lean), [Cut31](Cut31.lean), [Terminal31](Terminal31.lean), [Return31](Return31.lean), [Split31](Split31.lean) |
| Matrix test, contradiction, small orders, deletion | [Matrix31](Matrix31.lean), [Endgame31](Endgame31.lean), [Small31](Small31.lean), [Packing31](Packing31.lean) |

The helper lemmas expose their inputs. In particular, some take a walk estimate, a terminal bound or a robust existence theorem. [Chain31](Chain31.lean) proves the robust theorem from the original graph hypotheses. [Main31](Main31.lean) supplies it to the packing and Mathlib lemmas. These are the public results to audit.

For the typeset paper, run **bash Manuscript/build.sh** from the updated repository root with pdfLaTeX, AMS, Latin Modern, geometry and hyperref. The script writes the PDF and a [single-file arXiv source archive](../Manuscript/Girth31-arXiv.zip) to build/paper using Python 3 for packaging. Typesetting is independent of the Lean proof.

Bruno Márquez Rivera directed the work. OpenAI assistants generated the mathematical arguments, code and exposition. Codex (GPT-6) formalized and tested this revision. No human peer review is claimed.
