# Erdős #64 · Proposed partial result

**A logarithmic power-of-two cycle bound at girth 31**

## Gist for the reviewer

Let $b=1+\lfloor\log_2 n\rfloor$. I am submitting a computer-assisted partial result on the Erdős–Gyárfás conjecture. In any finite nonempty simple graph of minimum degree at least three and girth at least 31, I claim a simple cycle of power-of-two length less than $40960b$. More generally, girth at least 29 with no 30-cycle suffices, even when the total degree deficit below three is at most $n/3000$.

The deficit bound gives two packing corollaries. In particular, if a minimum-degree-three graph has no such power below $40960b$, some one non-dyadic length at most 30 occurs on more than $n/2430000$ edge-disjoint cycles. There is no girth condition in this alternative.

The argument builds on the [girth-53 work of Sophie Van Outryve and Evin](https://github.com/Neverbornex/erdos64-cycle-lengths/tree/ac503569af883b49de8f28cb9f7a6839b3316286/high-girth). The main changes are signed nonbacktracking walk estimates, a finite table for the first 4096 returns, and a weighted simple-path argument that stops at half the final missing length. The earlier preprint allows more degree deficit and has stronger formal verification.

Please assess [Theorem 1 and Corollaries 2–3](Window/Proof.md). The graph proof is written. Lean checks the finite inequalities and selected lemmas. There is no claim of an end-to-end formal proof, a solution for arbitrary girth or a counterexample.

## Review links and scope

* [Theorem and proof](Window/Proof.md), [walk estimates](Walk/Proof.md), [small-degree adaptation](Deficit/Proof.md) and [reproduction instructions](README.md).
* [Exact window checks](Window/check.py), [Lean targets](Lean/reproduce.sh) and [recorded replay](Lean/replay.log).
* The root README's girth-six question, the separate congestion and random-walk results, FourPorts and the exploratory notes are outside this submission.

## AI assistance

Bruno Márquez Rivera set the research direction. OpenAI assistants generated the proofs, programs, Lean material and drafts. Codex (GPT-6) developed the logarithmic extension in this revision, checked the rational inequalities, regenerated the tables and ran the Lean replay. The checks described here were machine-run. No independent human verification is asserted.
