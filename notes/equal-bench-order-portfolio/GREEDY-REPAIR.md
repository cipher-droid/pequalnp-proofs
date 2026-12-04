# What the ordered 3-color template tries, and why a bounded seed repair cannot fix it

This is about the posted width-two, 120-rule `UniformTemplate` only. Its [checked all-size soundness](https://github.com/open-goat/pequalnp-proofs/pull/146412) remains valid. The results below do not rule out a different polynomial-time 3-coloring algorithm.

## Graph-level description

For the given order, let `extend(S)` start at the independent set `S` and repeatedly add the least vertex with no neighbor already selected. Write `N(S)` for the union of neighborhoods of vertices in `S`. The template tests the following first-color classes, stopping at the first whose deletion leaves a bipartite graph:

1. `A0 = extend(∅)`.
2. For each `s` outside `A0`, in order, `extend({s} ∪ (A0 \ N({s})))`.

The trials all restart from the same base: they do **not** accumulate successful edits to it. The [exact round equivalence](VERTEX-EQUIVALENCE.md) kernel-checks the identities underlying this table and the graph-level update at the published clock. The reduction from those rounds to the separate greedy and bipartiteness search above is argued below and differentially tested, not an all-size Lean theorem. The concrete examples further below use verified Lean semantics.

### Round identities

Only the previous-round fields 79, 83, 86, 93, 96, 99, and 120 are read. They are initially empty. Write them as `g, P, D, A, B, C, ok`; the first and last are global flags, and the other five are unary in `x₁` (constant in `x₂`). Each round preserves this shape. To see the update, put `U = V \ (A∪B∪C)`, `L = V \ (A∪N(A))`, and let `s` be the least element of `V \ D` if one exists. Denote the singleton `{s}` by `seed`, or the empty set when there is no `s`.

| Rules | Quantity |
| --- | --- |
| 13–18 | `A` nonempty, `U`, and flags for `U` nonempty or empty |
| 19–25 | Transpose `A` via equality, apply adjacency and existential projection to get `N(A)`, then form `L` and its nonempty flag |
| 26, 29, 30, 32 | `failed = ¬ok ∧ U=∅`; `running = ¬ok ∧ U≠∅ ∧ (¬g ∨ A≠∅)`; the running cases with `L` nonempty or empty |
| 33–51 | `seed`, the trigger (`¬ok ∧ U≠∅ ∧ g ∧ A=∅ ∧ seed≠∅`), and `seed ∪ (P \ N(seed))` |
| 52–57 | The least element of `L`, selected by removing any element with a smaller witness |
| 58–78 | `toC = U ∩ N(B)` and `toB = U ∩ N(C)`; if both empty, `toB` instead gets the least of `U` |
| 79, 83, 86 | `g' = g ∨ failed`; on the first failure save `A` to both `P` and `D`; after a later failure add `seed` to `D`; otherwise leave `P,D` unchanged |
| 87–99 | If `ok`, keep the classes. If running and `L≠∅`, add the least of `L` to `A` and reset `B,C`. If running and `L=∅`, keep `A` and union `toB,toC` into `B,C`. If the seed trigger fires, start that first class and take `B=C=∅`. Otherwise clear the classes. |
| 100–120 | Set `ok'` iff the new classes cover all vertices and each class contains no edge |

In particular, rules 20, 46, 59, 64, 106, 109 and 113 can turn a unary predicate of `x₁` into a unary predicate of `x₂` by restricting to the diagonal and projecting away `x₁`. Applying an adjacency test and projecting away `x₂` then takes a neighborhood. The least-element tests use the explicit order rule on `(x₂,x₁)`. Because the graph is nonempty, existentially projecting a unary predicate away from its own coordinate gives the intended global nonemptiness flag.

Once `A` is maximal, the updates on `B,C` are a two-color wave on the remainder. If it is bipartite, every new boundary vertex goes to the opposite side from its already colored neighbors. That invariant follows by orienting a proper bipartition from the least uncolored vertex each time a new connected component starts. If the remainder is not bipartite no successful `ok` is possible: a cover by two independent sets gives a bipartition even if the sets overlap. Every productive round marks at least one more vertex; growing `A` and filling `B,C` take at most `n` rounds total per trial. A failed trial uses one additional reset; there are at most `n` trials because `A0` is nonempty. By `n(n+1) ≤ 120n²` rounds the acceptance flag is stable, so the template's fixed clock covers the entire search.

### A successful ordering always exists for colorable graphs

Given a proper 3-coloring, put any one color class first. The initial greedy pass includes every vertex of that class, since earlier members of the class never conflict. The remainder is an induced subgraph of the other two color classes and is bipartite. Thus the template accepts that order on its **first** trial. Conversely no order can make it accept a non-3-colorable graph, by the checked soundness result and invariance of colorability under relabeling. This is not an algorithm for finding the order without the coloring: a polynomial-time procedure guaranteed to supply an accepting order on yes-instances would decide 3-colorability by checking its output. `grouped_color_remainder` in Lean checks the graph-theoretic implication once the color class is placed first.

## Sharp seed bound, even without cut vertices

Take `k` ordered five-vertex blocks. Within a block, vertices `2,3,4` form a triangle; vertex `0` attaches to `2,3` and vertex `1` attaches to `3,4`. Between consecutive blocks join equally numbered triangle vertices by three matching edges. The original order is by block, then by vertex number. A proper coloring in block `i` is `(2,0,0,1,2) + i` modulo 3. The graph stays connected after deletion of any one vertex: there is a triangle lane unaffected by that deletion, and each surviving vertex can reach its copy of the lane within its block.

The initial greedy set is precisely vertices `0,1` of every block. Generalize one-seed repair: start with any independent set of seeds `S`, retain all old base vertices with no neighbor in `S`, and then extend the result to an independent first color class. **At least `k` seeds are necessary**, even if the extension may be chosen arbitrarily rather than greedily. Fewer seeds leave a block untouched. No cross-block edge reaches its old base vertices, so both remain selected. Each triangle vertex is adjacent to one of them and hence remains outside the first class. The surviving triangle prevents two-coloring.

The bound is tight: seed the color-zero triangle vertex of each block. The seeds and retained base vertices then give exactly the color-zero class, so the remainder is already bipartite and stays bipartite if the independent set grows. Thus no fixed bound on the size of seed sets, tried from this same base and order, makes this kind of repair complete. It does not rule out choosing a different order, decomposing across larger separators, or making cumulative changes.

`RepairFamily.lean` kernel-checks these claims for all `k`. The direct two-block instance has mask `31948189729722`. Against the original Lean definitions, `RepairExamples.lean` checks its adjacency, proper coloring, original rejection, and acceptance after putting color zero first (mask `8528501088448`).

## Breadth-first ordering: benefit and limit

Lean also checks that ascending-neighbor BFS rooted at zero recovers the previous 18-vertex circulant, with relabeled mask `10704428474276271730522418520867855994899990907`.

In the separate finite sweep of 2,636 connected modulo-colored circulants on 9 through 30 vertices, 230 input orders were rejected. Root-zero ascending BFS left 78 of those unresolved. Trying every root with both ascending- and descending-label neighbor scans left four unresolved. The first in the sweep is the 27-vertex circulant at offsets `±1, ±5, ±11`, with proper coloring `i ↦ i mod 3`; the literal evaluator rejects all 54 such BFS choices (20 distinct relabeled masks). The other three are recorded in the log. A BFS from root zero that **mixes** tie choices does recover the 27-vertex graph; the log gives that explicit order and the script checks it. The sweep does not cover every graph of a given order. The 27- and 30-vertex outcomes are computed, not Lean certificates.

## Replay

From the parent note directory, with the same pinned dependencies as the previous study:

```sh
bash replay.sh
python3 -B emit_repair_examples.py | diff -u RepairExamples.lean -
python3 -B repair_bench.py --exhaustive 6
```

`repair_bench.py` checks every labeled graph on 1–6 vertices, plus 312 seeded fixtures at larger sizes, against the literal rule evaluator. It compares the entire projected trace as well as the final answer: 34,179 graphs and 405,453 transitions before the triangle-chain and circulant fixtures. The exact rule list is `candidate.rules` (SHA-256 `ef832fe8a3482b6b08df9b23a40507d4b5b6b07e0f6e6da1e92259af40704ac9`). `results/repair-bench.txt` and `results/repair-audit.txt` contain the captured outputs.
