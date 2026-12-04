"""Check every retry of the pendant K4 graph against its predicted round count."""

from convergence_probe import pendant_clique
from greedy_repair import neighbors
from repair_bench import vertex_round


def verify(n: int) -> tuple[int, int, int]:
    graph = neighbors(n, pendant_clique(n))
    state = (1, 1, 1, 0, 0, 0, 0)
    clique, leaves, transitions = 0, 0, 0
    for k in range(1, n):
        prefix = (1 << k) - 1
        assert state == (1, 1, prefix, 0, 0, 0, 0)
        r = k if k < 4 else 1
        wing = (1 << r) | (((1 << n) - 1) ^ 15)
        remaining = 14 ^ (1 << r)
        clique += k < 4
        leaves += k >= 4
        for tick in range(1, n + 1):
            previous, state = state, vertex_round(graph, state)
            assert not state[-1], (n, k, tick, state)
            if tick == 1:
                assert state == (1, 1, prefix, 1 << k, 0, 0, 0)
            if 1 < tick <= n - 3:
                assert state[3].bit_count() == previous[3].bit_count() + 1
                assert previous[3] & ~state[3] == 0 and state[3] & ~wing == 0
            if tick == n - 3:
                assert state == (1, 1, prefix, wing, 0, 0, 0)
            if tick == n - 2:
                assert state == (1, 1, prefix, wing, 1, 0, 0)
            if tick == n - 1:
                assert state == (1, 1, prefix, wing, 1, remaining, 0)
            if tick == n:
                assert state == (1, 1, (1 << (k + 1)) - 1, 0, 0, 0, 0)
            transitions += 1
    assert vertex_round(graph, state) == state
    return clique, leaves, transitions


def main() -> None:
    sizes = (*range(4, 28), 32, 44, 64)
    clique, leaves, transitions = map(sum, zip(*(verify(n) for n in sizes)))
    print(f"PASS {len(sizes)} sizes, {clique} clique retries, {leaves} leaf retries, {transitions} transitions")


if __name__ == "__main__":
    main()
