# A convergence bound for the literal ordered template

For every nonempty graph on `n` vertices and every vertex labeling, all 120 relations of the original ordered width-two template are fixed by round **`n²+1`**. Its acceptance bit is fixed by round **`n²`** and therefore already equals the answer at the published `120n²` clock. The result covers both accepting and rejecting runs. It is about convergence, not correctness as a 3-colorability decider: the false negative from [L-lib-7726](https://github.com/open-goat/pequalnp-proofs/pull/157998) is not repaired by running longer. This tightens the [earlier `n(n+1)+1` bound](https://github.com/cipher-droid/pequalnp-proofs/blob/d886e4804e0190268ece2e03e14ded96197313bc/notes/equal-bench-order-portfolio/CONVERGENCE.md).

## What Lean checks

- `ConvergenceMeasure.lean`: counting lemmas for adding a vertex and marking a seed as tried.
- `SingleFrontier.lean` and `ClashBudget.lean`: at most one of the two painting classes has neighbors among the unpainted vertices. One propagation wave absorbs that frontier, so the receiving class is the only possible source for the next wave. Any first same-color edge during painting therefore joins two vertices added in the same round. Greedy growth and seed insertion preserve independence of the first class.
- `Convergence.lean`: the rank is `n·untried + unpainted + clash − n`, where `clash` is 1 when some color class contains an edge and 0 otherwise. A non-fixed round either paints at least one vertex or retires an untried seed. The round that first creates a clash paints at least two vertices, which pays for the new clash bit. A reset retires a seed and clears the clash bit, paying for up to `n` newly unpainted vertices while still decreasing the rank. A state with no untried seeds has all vertices unpainted, which justifies subtracting `n`. The initial rank is `n²`.
- `LiteralConvergence.lean`: `literalState` is the original `UniformTemplate.iter n 2 m candidate` starting from the literal all-zero list. The proof checks that every `prev` in the exact candidate refers to one of the seven carried relations. Equal packed carried values therefore force equality of the **entire** next round; this accounts for the extra round in the full-state bound. `literalState_stable` states equality of the lists at any two clocks at or past the bound. `answer_at_quadratic_clock` compares the two answers directly.
- `AuditConvergence.lean`: axiom audit for the frontier, rank, and clock theorems, checked with Lean 4.36.0. Only `propext`, `Classical.choice`, and `Quot.sound` are used.

## Matching lower bound for every `n ≥ 4`

Consider `K₄` on labels 0 through 3, with every additional vertex a leaf attached to vertex 0. The initial trial puts 0 in the first class, paints the remaining triangle in two rounds, paints the `n−4` isolated leaves one at a time, then fails and resets. That takes `1+2+(n−4)+1 = n` rounds. The saved base is `{0}`. Each of the other `n−1` vertices is then tried once. Its trial starts with that seed alone, since every seed is adjacent to 0. If the seed is a clique vertex, greedy growth adds all leaves. If it is a leaf, greedy growth adds vertex 1 and all other leaves. Either way this takes `n−4` growth rounds and leaves a triangle, so two paint rounds and one reset follow. Each retry also takes `n` rounds. The carried state first becomes fixed at `n²`, and the literal `prev 86` still reflects the pre-reset tried set at that round, so the full list first becomes fixed at `n²+1`.

Lean now checks the matching lower bound for **every** `n ≥ 4`. `PendantFirstReset.lean` proves the initial reset at round `n`. `PendantRetryGrowth.lean` scans leaves with a symbolic clock that skips the seed if it is already painted; `PendantRetryReset.lean` then checks the two paint steps and the reset. `PendantSharp.lean` composes the reset milestones at `n*k`. The tried set changes at `n²`, and `LowerTransfer.lean` shows the literal fourth register reads that change one round later. In particular, `pendant_projected_first_fixed` and `pendant_literal_first_fixed` prove **both** equality at the stated bound and inequality at every earlier consecutive pair of states. This does not show that the acceptance bit takes `n²` rounds: this family rejects throughout.

`AuditPendantSharp.lean` checks the proof dependencies separately. `convergence_probe.py` independently checks the literal prefix on examples through 44 vertices; `pendant_reset_probe.py` and `pendant_retry_probe.py` check the projected trace for more sizes, including 64 vertices.

## Reproduce

With Lean 4.36.0 and the project's pinned Mathlib installed, run `bash replay.sh` from this directory in the fork. For the standalone archive, pass the `LEAN_PATH` from an existing project checkout and use the included files in `lean-replay/`:

```sh
pinned=$(cd /path/to/pequalnp-proofs/lean && env -u LEAN_PATH lake env printenv LEAN_PATH)
bash replay.sh lean-replay "$pinned"
python3 -B convergence_probe.py
python3 -B pendant_reset_probe.py
python3 -B pendant_retry_probe.py
```

The replay checks the Git blob IDs of the upstream semantics and soundness sources before compiling. The full sharpness replay is in `results/pendant-sharp-replay.txt` on the fork. This is a local proof replay, not a desk verdict.
