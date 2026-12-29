# Short-cycle calculations and earlier results

## Full Girth31 proof

Run `bash Girth31/reproduce.sh` from the repository root to check [Theorem 1 and Corollaries 2–3](Window/Proof.md). The [reproduction guide](../Girth31/README.md) identifies the pinned dependencies, [Lean statements](../Girth31/Main31.lean) and [full replay](../Girth31/replay.log). The [submission draft](SUBMISSION.md) sets out the scope of review.

The graph theorem uses the Walk table and the propagation machinery of the [upstream high-girth proof](https://github.com/Neverbornex/erdos64-cycle-lengths/tree/ac503569af883b49de8f28cb9f7a6839b3316286/high-girth). The full replay includes the graph argument, the numerical comparison and the packing proofs.

## Earlier results and optional checks

The [walk proof](Walk/Proof.md) includes a separate interval alternative. The [congestion proof](Congestion/Proof.md) allows additional short cycles. The [deficit proof](Deficit/Proof.md) gives an independent spectral consequence and a packing bound without a logarithmic cutoff. These notes use different rates. The scope statements in those documents refer to those earlier results. Girth31 does not use the Crowd table, the older survival lemma or the exploratory notes.

The rest of this page describes the **optional Std-only check**. It checks the tables, selected Lean lemmas and additional arithmetic from the earlier work. Use the full Girth31 command above for the graph theorem.

From the repository root use Linux, Bash, Python 3.10 or later, GNU coreutils, sed, curl and Lean 4.28.0 (Std only). No Mathlib, C++ compiler or TeX installation is needed for this check. Use a clean checkout of the commit under review. The two commands below are alternatives.

```bash
bash ShortCycles/reproduce.sh
# Offline with the pinned upstream file already on disk
bash ShortCycles/reproduce.sh /absolute/path/to/GirthExistence.lean
```

The default downloads [GirthExistence.lean](https://github.com/Neverbornex/erdos64-cycle-lengths/blob/ac503569af883b49de8f28cb9f7a6839b3316286/high-girth/GirthExistence.lean) at commit `ac503569af883b49de8f28cb9f7a6839b3316286` from raw.githubusercontent.com. The recorded run used the local-file mode. Both check the source SHA-256, replace two renamed integer lemmas for Lean 4.28.0, and check the resulting SHA-256 again. The audit rejects a planted extra axiom, rebuilds the modules from source in a temporary directory and replays the named targets from an empty environment at trust level zero.

Expect the final line `PASS ShortCycles arithmetic, table regeneration and named kernel targets`. Allow several minutes. The [kernel transcript](Lean/replay.log) records the declarations and their axioms. Decisions are by kernel reduction. No native decision procedure is used.

## Individual steps

From this directory, the following can be run separately.

```bash
sha256sum --quiet -c SHA256SUMS
python3 -B Window/check.py
python3 -B Deficit/check.py
bash compare.sh
bash Lean/reproduce.sh /absolute/path/to/GirthExistence.lean
```

The first Python script checks the logarithmic extension. The second checks the earlier deficit, incidence and spectral estimates. The comparison script regenerates all three Lean data files from the two proposed column tables using integer arithmetic and compares them byte for byte. The checked arithmetic has no floating-point dependency.

To repeat the optional search for the candidate tables with a C++17 compiler, run `bash Walk/regenerate.sh` and `bash Congestion/regenerate.sh`. The floating-point search can vary between machines. Each resulting set of bounds goes through an exact check.

## Exploratory notes outside this submission

The [Other](Other) directory preserves separate work on girth 29, parity, forest identities, triangle expansions and the number of cubic vertices in a minimal counterexample. Each file is a working note. No priority or external verification is claimed for these notes. The included sample and finite checks can be run separately with Python 3. They are not dependencies of the logarithmic proof.
