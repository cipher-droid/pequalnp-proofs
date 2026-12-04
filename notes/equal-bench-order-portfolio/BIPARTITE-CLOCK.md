# Sharp n-round bound on bipartite graphs

For the **same 120-rule candidate** as [L-lib-7726](https://github.com/open-goat/pequalnp-proofs/pull/157998), the literal template accepts every nonempty bipartite graph on `n` vertices by round `n`, at every labeling. It accepts at every later clock too. The edgeless graph on `n` vertices is still rejected at every clock strictly below `n`, so the worst-case bound on bipartite graphs is exactly `n` rounds.

The two-coloring is a hypothesis used in the proof; it is not given to the algorithm. The older [round equivalence](VERTEX-EQUIVALENCE.md) relates the simplified machine to the seven live fields of the literal round. This result reads the literal acceptance mask at an arbitrary clock, not a modified evaluator on example graphs.

## Invariant and progress

1. The first class is independent. Every time it grows, the least available vertex is added, so no previous first-class vertex is removed. Both other classes are still empty.
2. After growth stops, the second and third classes are contained in opposite sides of a bipartition of the remainder. A frontier edge determines the opposite side for a newly painted vertex. If the frontier is empty, there is no edge between painted and unpainted vertices in the remainder. Flipping the bipartition on all unpainted vertices then puts the selected new root on the required side without breaking any edge condition.
3. At least one new vertex is painted on each non-accepting round. With all vertices painted, the three independent classes meet the original acceptance test. There is no failed trial or seed reset on this input class. A consistent accepted state is fixed.
4. On the edgeless input, exactly the first `k` vertices have been put in the first class after `k ≤ n` rounds, with both other classes empty. This gives the matching lower bound from the literal answer.

`BipartiteGuarantee.lean` proves `clockAnswer_bipartite` and `answer_of_bipartite`. `SharpClock.lean` proves `edgeless_earlier_rejects`. `FirstTrialSets.lean` and `FirstTrialPaint.lean` contain the independent-set and bipartition invariants. These are all-size proofs, not the result of the earlier finite sweeps. They do not assert a bound for arbitrary 3-colorable graphs, nor do they settle the P vs NP question.

## Replay

```sh
bash replay.sh
python3 -B emit_vertex_proof.py | diff -u VertexEquivalence.lean -
```

The replay includes a separate axiom audit, saved in `results/first-trial-audit.txt`.
