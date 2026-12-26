# Power-of-two cycles in pentagon packings

Research draft and local kernel replay, 25 December 2026.

Theorem 1 applies to a finite nonempty collection of disjoint pentagons with a matching between blocks covering at least four vertices in each block. There is no condition on the positions of unused vertices. Corollary 2 gives the cubic-graph version with at most one vertex per block adjacent outside the packing. None of these hypotheses requires a spanning packing, planarity or bounded treewidth.

The conclusion is a simple cycle of length 2^k with k at least 2. The packing need not have a block with five matched ports. A cubic counterexample to the general conjecture would have a 3-degenerate simple quotient for every pentagon packing. Existence of a suitable packing in an arbitrary graph of minimum degree three is not established.

## Review map

| Target | Inspect | Statement |
| --- | --- | --- |
| EG.Q.Net.extend | FourSites.lean, Probe.lean | Under dyadic-cycle avoidance, any phase-two path extends by 3, 4 or 5 fresh blocks without changing the old path. There is no finiteness hypothesis in this lemma. |
| EG.Q.four_sites | FourSites.lean, Defs.lean, Matching.lean | Port theorem for a nonempty finite family, using a covering list and an involution. |
| EG.four_ports_exact | ExactGraph.lean | Mathlib simple graph with exactly the cycle and matching edges. No other edges are available to the witness. |
| EG.four_port_subgraph | FourMathlib.lean | Matching in an arbitrary simple graph. Distinct used ports are paired across blocks. The host can be taken to contain just the specified edges. |
| EG.four_connections | FourMathlib.lean, LocalChart.lean | The finite cubic host supplies the partial matching. The only local hypothesis about escapes is Host.Thin. |
| EG.quotient_degenerate | Degenerate.lean | If no dyadic cycle is supported on the union, every nonempty subfamily contains a block with at most three distinct neighbors within the subfamily. |
| EG.four_core | Degenerate.lean | Minimum quotient degree four within a nonempty subfamily yields a cycle contained in its own union. |

In the three positive existence statements for an ambient graph, the conclusion uses Mathlib's SimpleGraph.Walk.IsCycle, an exact length equality and a containment predicate for every vertex in the support. Main.lean prints signatures and the relevant definitions. Inspect the containment clause separately from the cycle length. For a direct edge-by-edge statement of Theorem 1, inspect matchedGraph and four_ports_exact in ExactGraph.lean.

### Proof structure

* Defs, PentArith, Lift, Small and Third give the port model, choice of arcs, simplicity of the lift, short cases and the residue argument modulo seven. Matching extracts usable links and bounds the length of a list of distinct blocks.
* Net and Ports label quotient edges and prove that each requested turn is available. Schedule and Line use the list of blocks in reverse order. A prefix of the stored turn word is a suffix of the path word in the paper.
* Closing, Prefix and Returns handle repetitions through phase three. The ordinary arithmetic does not apply to the second delay. Overlap and Triangles exclude the two-return configurations used in the proof.
* Probe and Bypass show that a failed trial forces the specified exceptional pentagon. In the triangle case the second delay goes to a vertex previously certified fresh. FourSites proves the local extension and iterates it.
* Bridge and PackingBridge construct actual walks and extract the third edges in a cubic graph. In the port model an unused site is a fixed point, so the adjacency relation includes artificial loops. HasCycle.remove_loops discards them before transport to Mathlib.
* ExactGraph, LocalChart, FourMathlib and Degenerate give the host results. No proof imports KernelAudit.

The manuscript's full assertion about all-far triangles, the eight-block estimate, the six-edge cut criterion, the applications using MathLab or Tutte, and the running-time analysis have written proofs only. The local extension theorem in Lean specifies the length increment and the preserved path. The three trial words come from its proof. The Python implementation is a separate executable and has no role in kernel acceptance. The package is for independent review. No external review or priority determination is implied.

## Rebuild

From the repository root, run `bash reproduce.sh --lean` to prepare the pinned dependencies and verify all seven targets. The [root guide](../README.md) gives prerequisites and the full command including Python and the paper. From within this directory use the following lower-level commands after preparing the toolchain and Mathlib.

~~~sh
sha256sum -c SHA256SUMS
bash control.sh
bash verify.sh
~~~

The optional command `bash verify.sh --core` requires only Lean 4.28.0. In full mode verify.sh looks for Mathlib in the repository root's .lake/packages/mathlib or accepts a precompiled checkout under MATHLIB_DIR. The required revision is 8f9d9cff6bd728b17a24e163c9402775d9e6a365.

The negative control intentionally emits an exception with the text "unapproved axiom madeUp". It should exit successfully after rejecting that axiom. The supplied run used a fresh installation of Lean, a fresh checkout of Mathlib with its targeted official cache and a temporary build of the project. The proof sources and their checksums are included. No project .olean files are shipped. PROOF.sha256 identifies the sources and scripts. Erdos64_FourPorts_replay.log records the checksum checks, negative control, declarations and seven kernel replays. Its last line should read "PASS (full)".

KernelAudit.lean computes the dependency closure of each target, includes the associated constructors and inductive declarations, checks the axiom allowlist and rejects unsafe or partial declarations. It replays those declarations with LeanChecker.Replay in an empty environment at trust level zero, then checks the target type and value and the presence of every dependency. The seven closures overlap. Their sizes should not be added. The axioms are propext, Quot.sound and Classical.choice. The proof uses no sorry, native_decide, Lean.ofReduceBool or Lean.trustCompiler.

## Executable witness search

Use Python 3.10 or later with its standard library. Block b has ports numbered 5*b through 5*b+4 in cyclic order. The input is a JSON list of mates indexed by these vertex numbers. The value -1 represents an unused port. The output lists distinct vertices in cyclic order, without duplicating the first vertex. The function check(mate, cycle) tests a proposed list against the original graph.

~~~sh
python3 -B four_ports.py < delay5.json
python3 -B four_ports.py < local.json
python3 -B test_ports.py
~~~

The first example uses 24 blocks and reaches the two-delay branch. The expected witness has eight vertices. The second uses 10 blocks and requires the local search in this traversal order. Its witness has 16 vertices. These examples describe this implementation and ordering. They do not imply that every search strategy requires those branches.

The tests independently check edges and distinctness, enumerate the two-block matchings and turn words through length 13, exercise a shared central block and run seeded trials on packings of up to 100000 blocks. The counter entries in tests.log count instances that reached a branch, so counts can overlap. The largest tests use more memory because they also build an explicit edge set for independent checking.

## Paper

Compile Erdos64_FourPorts.tex twice with pdfLaTeX and the standard AMS, Latin Modern, geometry and hyperref packages. The PDF is included. The names and numbers of the seven Lean targets are mapped above and in Section 8.
