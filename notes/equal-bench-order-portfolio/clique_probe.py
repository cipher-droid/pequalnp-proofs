"""Check the candidate on fixed-order atoms split at clique separators of size ≤ 3."""

import argparse
import sys
from collections import Counter
from collections.abc import Iterator

from circulants import circulate
from greedy_repair import accepts, bits, block_family, edge_mask, neighbors, neighborhood
from witness import coloring, simulate


def components(graph: tuple[int, ...], remaining: int) -> list[int]:
    """Return the connected components of the induced subgraph."""
    parts: list[int] = []
    while remaining:
        reached = frontier = remaining & -remaining
        while frontier:
            frontier = neighborhood(graph, frontier) & remaining & ~reached
            reached |= frontier
        remaining ^= reached
        parts.append(reached)
    return parts


def cliques(graph: tuple[int, ...], vertices: int, bound: int) -> Iterator[int]:
    """Enumerate each clique of cardinality at most bound once."""
    yield 0
    if bound:
        for u in bits(vertices):
            bit = 1 << u
            vertices ^= bit
            for rest in cliques(graph, vertices & graph[u], bound - 1):
                yield bit | rest


def atoms(graph: tuple[int, ...]) -> Iterator[int]:
    """Split until no separating clique of size at most three remains."""
    work = [(1 << len(graph)) - 1]
    while work:
        vertices = work.pop()
        for cut in cliques(graph, vertices, 3):
            parts = components(graph, vertices ^ cut)
            if len(parts) > 1:
                work.extend(part | cut for part in reversed(parts))
                break
        else:
            yield vertices


def exact_piece_answers(graph: tuple[int, ...], parts: list[int]) -> list[bool]:
    """Evaluate each atom with the literal 120-rule interpreter in inherited order."""
    return [simulate(part.bit_count(), edge_mask(graph, list(bits(part))))[0] for part in parts]


def structured() -> None:
    """Verify a positive repair on the triangle chain and a limit on circulants."""
    for blocks in range(1, 21):
        graph, _ = block_family(blocks)
        parts = list(atoms(graph))
        sizes = Counter(p.bit_count() for p in parts)
        assert sizes == Counter({3: 3 * blocks, 6: blocks - 1})
        for part in parts:
            ns = list(bits(part))
            assert edge_mask(graph, ns) == {3: 7, 6: 29327}[len(ns)]
        assert all(exact_piece_answers(graph, parts))
        assert accepts(graph) == (blocks == 1)
    print(f"triangle chains: all pieces accepted through 20 blocks; last sizes = {dict(sizes)}")
    for n, offsets in ((18, (4, 7)), (27, (1, 5, 11))):
        graph = neighbors(n, circulate(n, offsets))
        parts = list(atoms(graph))
        assert parts == [(1 << n) - 1] and not any(exact_piece_answers(graph, parts))
        print(f"circulant n={n} offsets={offsets}: no clique separator of size <=3, still rejected")


def census(n: int) -> None:
    """Read the complete fixed-order false-negative list produced by orbitbench."""
    masks: set[int] = set()
    totals: dict[str, int] = {}
    repaired = split = 0
    for line in sys.stdin:
        tokens = line.split()
        if not tokens:
            continue
        if tokens[0] == "miss_identity":
            _, _, enc = tokens
            m = int(enc)
            assert m not in masks and coloring(n, m) is not None and not simulate(n, m)[0]
            masks.add(m)
            graph = neighbors(n, m)
            parts = list(atoms(graph))
            split += len(parts) > 1
            if len(parts) > 1 and all(exact_piece_answers(graph, parts)):
                repaired += 1
        elif tokens[0] == f"n={n}" or tokens[0] == "policy=identity":
            for token in tokens[1:]:
                word, value = token.split("=", 1)
                if value.isdigit():
                    totals[word] = int(value)
    assert totals["false_negative"] == len(masks)
    assert totals["graphs"] >= totals["colorable"] >= len(masks)
    print(f"n={n} representatives={totals['graphs']} colorable={totals['colorable']} original_misses={len(masks)}")
    print(f"has_clique_separator={split} repaired={repaired} still_rejected={len(masks) - repaired}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--census", type=int, choices=(9, 10, 11))
    args = parser.parse_args()
    if args.census:
        census(args.census)
    else:
        structured()


if __name__ == "__main__":
    main()
