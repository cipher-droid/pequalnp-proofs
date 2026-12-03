"""Vertex-level model of the posted 120-rule ordered 3-color template."""

from collections.abc import Iterator


def bits(mask: int) -> Iterator[int]:
    """Yield vertex indices from lowest to highest."""
    while mask:
        lo = mask & -mask
        yield lo.bit_length() - 1
        mask ^= lo


def neighbors(n: int, graph: int) -> tuple[int, ...]:
    """Read the lower-triangular edge mask, independently of the rule evaluator."""
    result = [0] * n
    edge = 1
    for v in range(n):
        for u in range(v):
            if graph & edge:
                result[u] |= 1 << v
                result[v] |= 1 << u
            edge <<= 1
    return tuple(result)


def neighborhood(graph: tuple[int, ...], vertices: int) -> int:
    """Union of the neighborhoods of the given vertices."""
    result = 0
    for v in bits(vertices):
        result |= graph[v]
    return result


def greedy_extend(graph: tuple[int, ...], kept: int) -> int:
    """Extend a supplied independent set by admitting available vertices in order."""
    available = ((1 << len(graph)) - 1) & ~(kept | neighborhood(graph, kept))
    while available:
        lo = available & -available
        kept |= lo
        available &= ~(lo | graph[lo.bit_length() - 1])
    return kept


def repair(graph: tuple[int, ...], base: int, seeds: int) -> int:
    """Keep base vertices nonadjacent to any seed, then greedily extend."""
    return greedy_extend(graph, seeds | (base & ~neighborhood(graph, seeds)))


def bipartite(graph: tuple[int, ...], remaining: int) -> bool:
    """Check the induced subgraph by an ordinary queue-based 2-color test."""
    colors = [-1] * len(graph)
    for root in bits(remaining):
        if colors[root] != -1:
            continue
        colors[root] = 0
        queue = [root]
        for u in queue:
            for v in bits(graph[u] & remaining):
                if colors[v] == colors[u]:
                    return False
                if colors[v] == -1:
                    colors[v] = 1 - colors[u]
                    queue.append(v)
    return True


def candidates(graph: tuple[int, ...]) -> Iterator[int]:
    """First the greedy base, then one repaired set per vertex outside it."""
    base = greedy_extend(graph, 0)
    yield base
    for seed in bits(((1 << len(graph)) - 1) ^ base):
        yield repair(graph, base, 1 << seed)


def accepts(graph: tuple[int, ...]) -> bool:
    """Decide whether a candidate first color class leaves a bipartite remainder."""
    full = (1 << len(graph)) - 1
    return any(bipartite(graph, full ^ first) for first in candidates(graph))


def bfs_order(graph: tuple[int, ...], root: int, descending: bool) -> list[int]:
    """Queue BFS from root, with ties all ascending or all descending by label."""
    order = [root]
    unseen = ((1 << len(graph)) - 1) ^ (1 << root)
    for u in order:
        fresh = graph[u] & unseen
        unseen ^= fresh
        batch = list(bits(fresh))
        order.extend(reversed(batch) if descending else batch)
    return order + list(bits(unseen))


def edge_mask(graph: tuple[int, ...], order: list[int]) -> int:
    """Relabel adjacency through order[new_label] = old_label."""
    result = 0
    edge = 1
    for j, v in enumerate(order):
        for i in range(j):
            if graph[v] & (1 << order[i]):
                result |= edge
            edge <<= 1
    return result


def block_family(blocks: int) -> tuple[tuple[int, ...], tuple[int, ...]]:
    """Return the triangle-chain graph and its explicit proper 3-coloring."""
    graph = [0] * (5 * blocks)

    def link(u: int, v: int) -> None:
        graph[u] |= 1 << v
        graph[v] |= 1 << u

    for i in range(blocks):
        start = 5 * i
        for a, b in ((0, 2), (0, 3), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)):
            link(start + a, start + b)
        if i:
            for j in (2, 3, 4):
                link(start + j - 5, start + j)
    coloring = tuple((i + c) % 3 for i in range(blocks) for c in (2, 0, 0, 1, 2))
    return tuple(graph), coloring
