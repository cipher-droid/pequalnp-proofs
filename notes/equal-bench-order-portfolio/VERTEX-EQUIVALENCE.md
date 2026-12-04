# Exact all-size semantics of the ordered 3-color template

[PR #157998](https://github.com/open-goat/pequalnp-proofs/pull/157998) proved a finite counterexample: swapping two labels changes the decision of the 120-rule candidate on the same 3-colorable nine-vertex graph. The result here is different: Lean checks the equivalence from the published bit-mask evaluator to an explicit graph-level machine for **every nonempty graph size, edge mask, and actual run clock**.

## The replacement machine

The live state is five vertex sets and two flags. The vertex sets are a saved base independent set, the set of tried seed indices, and the current three color classes. The flags say whether the initial attempt failed and whether the assigned classes have passed the acceptance test. A round does one of the following:

- Keep an accepted assignment.
- Add the least available vertex to the tentative first class.
- Grow the other two classes from their already colored neighbors, starting a new component if there is no frontier.
- Reset and, when eligible, try the next seed. A seeded attempt restarts from that seed and the saved base vertices nonadjacent to it.

`BranchMachine.lean` expresses these branches as `branchStep`; `answer_eq_branch` proves the original acceptance bit equals the reduced machine's bit after the same `120 * n²` clock. `iter_matches` gives the full seven-register correspondence for any number of rounds, not only the final answer. No graph enumeration is used for these theorems. The initial state is empty, and no other previous-round registers are needed.

## How the proof is checked

1. `RoundEncoding.lean` gives the precise correspondence between bit masks and relations on `Fin n`. `Fits` covers both the valid cells and the absence of high bits, which is needed when interpreting the final full-mask equality. The coordinate proofs follow the published all-size soundness proof `L-lib-7508`.
2. `VertexMachine.lean` defines the set-and-flag update, without the literal 120 instructions.
3. `VertexEquivalence.lean` checks the actual rule at every one of the 120 positions, and the proof for that position uses only previous-state fields or earlier positions. Its 120 local facts are generated from `candidate.rules`; each occurrence of `by rfl` checks the rule against `VerifiedPortfolio.candidate`, so the Python generator cannot change which literal is being certified. It uses the round-position lemma from `PortfolioWitness.lean`, whose argument follows the checked ten-vertex proof `L-lib-7514`. Induction then covers any number of rounds.
4. `BranchMachine.lean` checks equivalence of the masked unions and the explicit branches. It also checks that a consistent accepted state is fixed.

This proves the graph-level **round recurrence** and clock correspondence. It does not kernel-check the further analytical shortcut from that recurrence to testing maximal independent sets with a separate bipartiteness routine. The [all-graph convergence result](CONVERGENCE.md) uses the recurrence to bound the time to a literal fixed point, and the [bipartite clock result](BIPARTITE-CLOCK.md) separately gives a sharp acceptance bound on that input class. No theorem here resolves P vs NP.

## Replay

```sh
bash replay.sh
python3 -B emit_vertex_proof.py | diff -u VertexEquivalence.lean -
```

The replay uses the pinned Lean 4.36.0 and Mathlib, and checks the blob IDs of the upstream semantics and soundness sources. `results/vertex-audit.txt` lists the axioms for the main theorems. The earlier differential runs are included as separate evidence: the n=9 run covered 274,668 graph6 representatives, 8,837,480 transitions, and only the chosen labeling of each representative (`results/representative-9.txt`).
