# Erdős #64 · FourPorts

**Power-of-Two Cycles in Pentagon Packings with Four Matched Vertices per Pentagon**

Bruno Márquez Rivera · 25 December 2026

A partial result on the [Erdős–Gyárfás conjecture](https://www.erdosproblems.com/64). The general problem remains open.

[Paper](FourPorts/Erdos64_FourPorts.pdf) · [LaTeX](FourPorts/Erdos64_FourPorts.tex) · [Lean proof map](FourPorts/README.md) · [Theorem statements](FourPorts/Main.lean) · [Kernel replay log](FourPorts/Erdos64_FourPorts_replay.log)

## What is proved

Let a finite nonempty family of pairwise vertex-disjoint 5-cycles be joined by a matching between distinct cycles. If the matching covers at least four vertices of each cycle, the union of just these edges contains a simple cycle of length $2^k$ for some integer $k\ge 2$. Unmatched ports may occur anywhere. The family need not be spanning, and there are no planarity or treewidth assumptions.

* [EG.four_ports_exact](FourPorts/ExactGraph.lean) states this directly for a Mathlib simple graph. Its adjacency relation includes only the five cyclic edges in each block and the chosen matching edges between blocks.
* [EG.four_connections](FourPorts/FourMathlib.lean) derives the cubic-graph version. At most one vertex of each pentagon may have a neighbor outside the union. This includes all nonempty finite simple cubic graphs with a pentagon factor.
* [EG.quotient_degenerate and EG.four_core](FourPorts/Degenerate.lean) give a local obstruction. If the union supports no dyadic cycle, each nonempty subfamily has a block joined to at most three other blocks in that subfamily.

The proof extends a path with three possible patterns of near and far turns. A detour through a triangle certifies that a second delay visits a fresh block. The proof needs no enumeration of host graphs. The [Python search](FourPorts/four_ports.py) is a separate way to obtain explicit witnesses.

**Scope.** No assertion is made that all graphs of minimum degree three admit such a packing. The six-edge cut criterion, the further applications and the running time analysis have written proofs only. Section 8 of the manuscript lists the seven Lean targets. The checks here are reproducibility evidence. They do not establish publication priority or external peer review.

## Reproduce from a clean checkout

On Ubuntu 24.04 x86-64, the following commands install the system prerequisites and run everything. For an immutable review, check out the commit supplied with the submission before running the script.

~~~sh
sudo apt-get update
sudo apt-get install -y git curl ca-certificates tar gzip zstd build-essential python3 texlive-latex-base texlive-latex-recommended texlive-fonts-recommended lmodern
git clone https://github.com/bmr3/Erdos64.git
cd Erdos64
bash reproduce.sh
~~~

The default command checks both checksum manifests, builds the proof, tests the rejection of an unapproved axiom, replays all seven targets, runs the Python tests and builds the manuscript twice with pdfLaTeX. Look for `PASS FourPorts --all`. Logs go to `build/lean.log` and `build/python.log`. The rebuilt PDF goes to `build/paper/`. TeX distribution and font versions may affect PDF bytes.

### Individual checks

| Command from the repository root | Coverage |
| --- | --- |
| `bash reproduce.sh --core` | Standard Lean library only, two kernel targets and negative control |
| `bash reproduce.sh --lean` | All seven kernel targets and negative control, no Python or TeX required |
| `bash reproduce.sh --python` | Two explicit examples and the deterministic witness test suite, Python 3.10+ |
| `bash reproduce.sh --paper` | Typeset the seven-page paper from its source |

When Lean is absent on Linux x86-64, the script installs a checksum-pinned elan release into this checkout's ignored `.lake/` directory. Elan uses [lean-toolchain](FourPorts/lean-toolchain) to select Lean 4.28.0. Other platforms need Lean and Lake on PATH, Bash and GNU sha256sum. The initial run requires network access and several GB of free disk. No credentials or paid services are required.

The full proof uses Mathlib [8f9d9cf](https://github.com/leanprover-community/mathlib4/tree/8f9d9cff6bd728b17a24e163c9402775d9e6a365). The script clones the pinned release and retrieves the official cache for the two import roots and their dependencies. It falls back to a source build of missing dependencies. A prepared checkout can be supplied as `MATHLIB_DIR=/absolute/path/to/mathlib bash reproduce.sh --lean`. All FourPorts modules are compiled from source into a new temporary directory on every run. No project build products are distributed.

The expected refusal of `madeUp` tests the audit in a separate temporary module. Its exception is followed by `PASS rejected an additional axiom`. Each real target must pass in an empty Lean kernel environment accepting only `propext`, `Classical.choice` and `Quot.sound`. See [the audit source](FourPorts/KernelAudit.lean).

## Attribution

OpenAI Codex assisted with the argument, implementation, testing and manuscript. Section 1 discusses MathLab's pentagon truncations and the mixed triangle expansions studied by Cinna Davis and OpenAI Codex. This repository focuses on the pentagon packing itself.
