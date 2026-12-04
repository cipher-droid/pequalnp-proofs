# Reversing the ordered 3-coloring template helps, but does not fix it

The [120-rule template's all-size soundness](https://github.com/open-goat/pequalnp-proofs/pull/146412) means that it never says yes to a non-3-colorable graph. Trying it on both the input order and its reverse preserves that guarantee. The Lean code here verifies the reversal of the actual edge mask, connects it to the merged soundness proof, and proves that soundness is also preserved when gluing colorings of disjoint components.

## Lean-checked counterexample to two passes

The 3-colorable mask `32284067123079174474` on 12 vertices is unchanged by reversal. The template rejects it, so the two-pass wrapper rejects it as well. It has no edges between vertices `0..5` and `6..11`. Each block is accepted when run separately: their masks are `22858` and `14425`, respectively. This is a failure of closure under disjoint union for the template. A one-position cyclic shift, mask `520167981755400912`, also recovers this example. The supplied proof checks the adjacency maps, coloring, and answers against `UniformTemplate`. It does not rule out other order portfolios or establish completeness for any of them.

Adding the single bridge `2–9` gives connected mask `32284067397957081418`. Lean verifies a walk from vertex zero to every vertex, the coloring, reflection invariance, and rejection under both orders. A one-position cyclic shift, mask `520167982292271824`, again succeeds. Hence splitting connected components repairs the disconnected example, but does not repair the connected one. In the controlled sample `connected.py`, 3 of 72 distinct connected reflection-fixed graphs missed both orders (a computational count).

There is also a 20-edge counterexample, mask `32288571856586300362`, with **no articulation vertex**. Lean checks paths avoiding each of the 12 possible deleted vertices, 3-colorability, reversal invariance, and rejection in both passes. Its one-step cyclic shift `520172382083678968` is accepted. Splitting at connected components or single cut vertices thus does not fix every failure of this two-order portfolio.

## A connected graph that defeats all rotations and reflections

The 18-vertex circulant with edges at offsets **±4 and ±7** has mask `809105084763195980874601769255278713252218944`. The map `v ↦ v mod 3` is a proper coloring. Lean checked that the graph is connected, every one of the 18 rotations and every one of the 18 reflections gives exactly the same mask, and the template rejects it. Thus no portfolio restricted to rotations and reflections fixes this example. The search `circulants.py` checked 122 connected modulo-colored circulants before finding this witness; it is not a minimum-order claim.

- `OrderPortfolio.lean` proves coloring pullback and the disjoint-block gluing rule.
- `ReverseMask.lean` proves the edge relabeling and the generic two-pass rule.
- `VerifiedPortfolio.lean` instantiates soundness for this exact template using `L-lib-7508`.
- `PortfolioWitness.lean` certifies the counterexample. It uses the fast evaluator and correctness argument adapted from [k-sandhu's L-lib-7514](https://github.com/open-goat/pequalnp-proofs/pull/146407), in addition to the new witness and tests.
- `results/lean-audit.txt` gives the kernel axiom audit (only `propext`, `Classical.choice`, and `Quot.sound`).

Replay with Lean 4.36.0 and the pinned Mathlib cache from this repository:

```sh
bash replay.sh
```

## Follow-up: how the template searches

- [Exact round equivalence](VERTEX-EQUIVALENCE.md): Lean checks the candidate's five vertex sets and two flags against the literal template for every nonempty graph size and every run length.
- [Sharp bipartite clock](BIPARTITE-CLOCK.md): the literal template accepts by round `n` on every bipartite graph on `n` vertices; the edgeless graph requires exactly `n` rounds.
- [Exact worst-case convergence](CONVERGENCE.md): Lean checks that all 120 literal registers stabilize by `n²+1` on every nonempty graph and that this bound is attained for every `n ≥ 4` by the pendant-clique family. The official answer is already determined at `n²`; the lower bound is on the state, not the answer.
- [Greedy repair note](GREEDY-REPAIR.md): a graph-level derivation of the candidate, a Lean-checked family requiring an unbounded number of simultaneous repair seeds, and tests of breadth-first reordering.
- [Clique-separator fallback](CLIQUE-SEPARATORS.md): verified coloring gluing, an explicit split that repairs the triangle chains, and a fixed-order benchmark.

## Computed evidence, not Lean completeness claims

| Test set | Input order misses | Reverse order misses | Both miss |
| --- | ---: | ---: | ---: |
| 88,500 colorable representatives among all 274,668 nine-vertex graph classes | 0 | 0 | 0 |
| 2,109,828 colorable representatives among all 12,005,168 ten-vertex graph classes | 233 | 0 | 0 |
| 1,000,000 planted 3-coloring draws at eleven vertices, including possible repeats | 245 | 218 | 0 |

The representative orders come from `geng` 2.8.9; they are not a census of every labeling. At ten vertices the benchmark classified every representative with the coloring oracle, but did not run the template on the noncolorable ones. The kernel soundness theorem supplies the general no-false-positives guarantee. For each of the two known nine- and ten-vertex rejection witnesses, the separate orbit check enumerated all its labelings: on the nine-vertex witness, 4,976 of 362,880 labelings were rejected in one pass; at ten, 37,980 of 3,628,800 were rejected. Reversal recovered every one **in those two graph classes**. The reflection-fixed 12-vertex graph shows why none of those positive counts implies correctness at every size.

From this directory, with `geng` from [nauty 2.8.9](https://pallini.di.uniroma1.it/) on `PATH`:

```sh
g++ -std=c++20 -O3 -Wall -Wextra -Werror orbitbench.cpp -o orbitbench
set -o pipefail
geng 9 | ./orbitbench candidate.rules 9 census
geng 10 | ./orbitbench candidate.rules 10 census-colorable
./orbitbench candidate.rules 9 orbit 58046486794
./orbitbench candidate.rules 10 orbit 29701506797642
./orbitbench candidate.rules 11 plant 1000000
python3 -B find_reflection.py 200
python3 -B connected.py
python3 -B biconnected.py
python3 -B circulants.py
```

The independent Python evaluator reproduced all the concrete outcomes and agreed with the optimized C++ evaluator on 675 test masks at orders 9, 10, and 11. The main sweeps ran locally, with the nine-vertex run taking about 29 seconds and the ten-vertex representative run about 14 seconds. Raw output is in `results/`.
