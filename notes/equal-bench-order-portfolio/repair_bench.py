"""Differential replay for the graph-level template and the seed lower bound."""

import argparse
from functools import reduce
from itertools import combinations
from math import gcd
from random import Random

from circulants import circulate
from greedy_repair import (
    accepts,
    bfs_order,
    bipartite,
    bits,
    block_family,
    edge_mask,
    greedy_extend,
    neighbors,
    neighborhood,
    repair,
)
from witness import simulate


SLOTS = (79, 83, 86, 93, 96, 99, 120)


def vertex_round(graph: tuple[int, ...], state: tuple[int, ...]) -> tuple[int, ...]:
    """One round, retaining the seven unary columns read by the next round."""
    full = (1 << len(graph)) - 1
    tried_base, base, tried, a, b, c, accepted = state
    untouched = full ^ (a | b | c)
    failed = not accepted and untouched == 0
    running = not accepted and untouched != 0 and (not tried_base or a != 0)
    available = full ^ (a | neighborhood(graph, a))
    seed_choices = full ^ tried
    seed = seed_choices & -seed_choices
    if accepted:
        next_a, next_b, next_c = a, b, c
    elif running and available:
        next_a, next_b, next_c = a | (available & -available), 0, 0
    elif running:
        b_grow = untouched & neighborhood(graph, c)
        c_grow = untouched & neighborhood(graph, b)
        if not (b_grow or c_grow):
            b_grow = untouched & -untouched
        next_a, next_b, next_c = a, b | b_grow, c | c_grow
    elif untouched and tried_base and not a and seed:
        next_a, next_b, next_c = seed | (base & ~neighborhood(graph, seed)), 0, 0
    else:
        next_a, next_b, next_c = 0, 0, 0

    covered = (next_a | next_b | next_c) == full
    independent = not any(group & neighborhood(graph, group) for group in (next_a, next_b, next_c))
    return (
        int(tried_base or failed),
        base | (a if failed and not tried_base else 0),
        tried | ((seed if tried_base else a) if failed else 0),
        next_a,
        next_b,
        next_c,
        int(covered and independent),
    )


def compare(n: int, mask: int) -> int:
    """Compare answer, entire projected trace, and the finite clock bound."""
    graph = neighbors(n, mask)
    full = (1 << n) - 1
    repeat = sum(1 << (n * i) for i in range(n))
    trace: list[tuple[int, ...]] = []
    _, (prefix, period) = simulate(n, mask, trace)
    assert period == 1 and prefix <= n * (n + 1), (n, mask, prefix, period)
    states = []
    for row in trace:
        slots = tuple(row[i] & full for i in SLOTS)
        assert all(row[i] == x * repeat for i, x in zip(SLOTS, slots, strict=True))
        assert slots[0] in (0, full) and slots[-1] in (0, full)
        states.append((int(slots[0] == full), *slots[1:6], int(slots[-1] == full)))
    assert states[0] == (0,) * len(SLOTS)
    for t, (cur, nxt) in enumerate(zip(states, states[1:])):
        assert vertex_round(graph, cur) == nxt, (n, mask, t, cur, nxt)
    assert bool(states[-1][-1]) == accepts(graph), (n, mask)
    return len(states) - 1


def family_trials(up_to: int) -> None:
    """Check explicit two-sided seed bounds and use the literal template on small members."""
    for blocks in range(1, up_to + 1):
        graph, coloring = block_family(blocks)
        n = len(graph)
        mask = edge_mask(graph, list(range(n)))
        assert all(coloring[u] != coloring[v] for u in range(n) for v in bits(graph[u]))
        base = greedy_extend(graph, 0)
        assert set(bits(base)) == {5 * i + a for i in range(blocks) for a in (0, 1)}
        assert accepts(graph) == (blocks == 1)
        full = (1 << n) - 1
        seeds = sum(1 << v for v in range(n) if v % 5 >= 2 and coloring[v] == 0)
        assert seeds.bit_count() == blocks and not (seeds & neighborhood(graph, seeds))
        assert bipartite(graph, full ^ repair(graph, base, seeds))
        if blocks <= 3:
            for size in range(blocks):
                for vs in combinations(range(n), size):
                    trial = sum(1 << v for v in vs)
                    if not (trial & neighborhood(graph, trial)):
                        assert not bipartite(graph, full ^ repair(graph, base, trial))
        if blocks <= 6:
            compare(n, mask)
        color_order = sorted(range(n), key=coloring.__getitem__)
        laid_out = edge_mask(graph, color_order)
        assert accepts(neighbors(n, laid_out))
        if blocks <= 6:
            compare(n, laid_out)
        if blocks <= 6:
            print(f"triangle chain blocks={blocks} n={n} mask={mask} accepted={accepts(graph)}")
    print(f"triangle chains: explicit upper seeds and color order checked through {up_to} blocks")


def bfs_trials() -> None:
    """Enumerate the declared connected modulo-colored circulants, not all graphs."""
    tested = base_misses = root0_misses = 0
    seen: set[tuple[int, tuple[int, ...]]] = set()
    failures = []
    for n in range(9, 31):
        for modulus in (2, 3):
            if n % modulus:
                continue
            pool = [d for d in range(1, n // 2 + 1) if d % modulus]
            for size in range(1, len(pool) + 1):
                for offsets in combinations(pool, size):
                    key = n, offsets
                    if key in seen or reduce(gcd, (n, *offsets)) != 1:
                        continue
                    seen.add(key)
                    tested += 1
                    mask = circulate(n, offsets)
                    graph = neighbors(n, mask)
                    if accepts(graph):
                        continue
                    base_misses += 1
                    assert all(u % modulus != v % modulus for u in range(n) for v in bits(graph[u]))
                    orders = [bfs_order(graph, root, desc) for root in range(n) for desc in (False, True)]
                    masks = [edge_mask(graph, order) for order in orders]
                    assert all(sorted(order) == list(range(n)) for order in orders)
                    outcomes = [accepts(neighbors(n, p)) for p in masks]
                    root0_misses += not outcomes[0]
                    if not any(outcomes):
                        assert not simulate(n, mask)[0]
                        for p in set(masks):
                            compare(n, p)
                            assert not simulate(n, p)[0]
                        failures.append(key)
                        print(f"BFS misses: n={n} offsets={offsets} mask={mask} orders={2*n} distinct_masks={len(set(masks))}")
    print(f"circulant sweep: {tested=} {base_misses=} {root0_misses=} all_roots_misses={len(failures)}")
    assert (tested, base_misses, root0_misses, len(failures)) == (2636, 230, 78, 4)
    assert failures[0] == (27, (1, 5, 11))

    mask = circulate(18, (4, 7))
    graph = neighbors(18, mask)
    compare(18, mask)
    order = bfs_order(graph, 0, False)
    image = edge_mask(graph, order)
    compare(18, image)
    assert not simulate(18, mask)[0] and simulate(18, image)[0]
    print(f"18-vertex positive BFS0: order={order} relabeled_mask={image}")

    # This is still queue BFS, but it chooses ties differently at different steps.
    mask27 = circulate(27, (1, 5, 11))
    g27 = neighbors(27, mask27)
    mixed = [0, 22, 16, 1, 5, 11, 26, 6, 23, 21, 17, 15, 12, 2, 10, 4, 25, 7, 18, 24, 20, 14, 13, 3, 9, 8, 19]
    assert sorted(mixed) == list(range(len(g27)))
    next_index = 1
    seen = 1 << mixed[0]
    for u in mixed:
        fresh = g27[u] & ~seen
        assert set(mixed[next_index:next_index + fresh.bit_count()]) == set(bits(fresh))
        next_index += fresh.bit_count()
        seen |= fresh
    assert next_index == len(g27)
    new_mask = edge_mask(g27, mixed)
    compare(27, new_mask)
    assert simulate(27, new_mask)[0]
    print(f"27-vertex positive mixed BFS0: order={mixed} relabeled_mask={new_mask}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--exhaustive", type=int, choices=range(1, 7), default=5)
    args = parser.parse_args()
    tested, transitions = 0, 0
    for n in range(1, args.exhaustive + 1):
        count = 1 << (n * (n - 1) // 2)
        transitions += sum(compare(n, m) for m in range(count))
        tested += count
        print(f"literal differential completed all {count} labeled n={n} masks", flush=True)
    random = Random(9720)
    for n in (7, 9, 12, 18, 27, 30):
        cap = 1 << (n * (n - 1) // 2)
        masks = [0, cap - 1, *(random.randrange(cap) for _ in range(50))]
        transitions += sum(compare(n, m) for m in masks)
        tested += len(masks)
    print(f"literal differential total: {tested} graphs, {transitions} transitions (before structured fixtures)", flush=True)
    family_trials(12)
    bfs_trials()


if __name__ == "__main__":
    main()
