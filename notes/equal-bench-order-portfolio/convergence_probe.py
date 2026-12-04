"""Check small labeled graphs and the pendant-clique family against the convergence bounds."""

from itertools import combinations

from greedy_repair import neighbors, neighborhood
from repair_bench import vertex_round
from witness import simulate


def live_prefix(n: int, mask: int) -> int:
    """Check that the ranking function decreases on every non-fixed transition."""
    graph = neighbors(n, mask)
    full = (1 << n) - 1
    state = (0,) * 7

    def rank(s: tuple[int, ...]) -> int:
        tried, a, b, c = s[2:6]
        untried = (full ^ tried).bit_count()
        unpainted = (full ^ (a | b | c)).bit_count()
        conflict = any(group & neighborhood(graph, group) for group in (a, b, c))
        return n * untried + unpainted + conflict - n

    for t in range(n * n + 1):
        tried_base, base, tried, a, b, c, _ = state
        free = full ^ (a | b | c)
        assert not (full ^ (a | neighborhood(graph, a))) or not (b or c), (n, mask, t)
        assert tried_base or not tried, (n, mask, t)
        assert not (tried_base and a) or tried != full, (n, mask, t)
        assert not (free & neighborhood(graph, b) and free & neighborhood(graph, c)), (n, mask, t)
        assert not (a & neighborhood(graph, a) or base & neighborhood(graph, base)), (n, mask, t)
        assert rank(state) >= 0, (n, mask, t)
        next_state = vertex_round(graph, state)
        if state == next_state:
            return t
        assert rank(next_state) < rank(state), (n, mask, t, state, next_state)
        state = next_state
    raise AssertionError((n, mask, 'not fixed'))


def pendant_clique(n: int) -> int:
    """K4 on vertices 0 through 3, with every other vertex a leaf at 0."""
    edges = (*combinations(range(4), 2), *((0, v) for v in range(4, n)))
    return sum(1 << (v * (v - 1) // 2 + u) for u, v in edges)


def main() -> None:
    counts = []
    for n in range(1, 7):
        count = 1 << (n * (n - 1) // 2)
        maximum = max(live_prefix(n, mask) for mask in range(count))
        counts.append(count)
        print(f'n={n} labeled_masks={count} max_live_prefix={maximum}')
    print(f'PASS labeled_masks={sum(counts)}')

    for n in (*range(4, 11), 16, 24, 32, 44):
        mask = pendant_clique(n)
        live = live_prefix(n, mask)
        trace: list[tuple[int, ...]] = []
        accepted, (literal, period) = simulate(n, mask, trace)
        assert (live, literal, period, accepted) == (n * n, n * n + 1, 1, False), (n, mask)
        print(f'pendant_clique n={n} live_prefix={live} literal_prefix={literal} period={period} accepted={accepted}')


if __name__ == '__main__':
    main()
