"""Cross-check every first-trial register of the pendant K4 graph family."""

from convergence_probe import pendant_clique
from greedy_repair import neighbors
from repair_bench import vertex_round


def expected(n: int, step: int) -> tuple[int, ...]:
    if step == 1:
        return 0, 0, 0, 1, 0, 0, 0
    if step == 2:
        return 0, 0, 0, 1, 2, 0, 0
    if step == n:
        return 1, 1, 1, 0, 0, 0, 0
    filled = 2 | sum(1 << vertex for vertex in range(4, step + 1))
    return 0, 0, 0, 1, filled, 12, 0


def main() -> None:
    sizes = (*range(4, 33), 44, 64)
    for n in sizes:
        graph = neighbors(n, pendant_clique(n))
        state = (0,) * 7
        for step in range(1, n + 1):
            state = vertex_round(graph, state)
            wanted = expected(n, step)
            assert state == wanted, (n, step, state, wanted)
    print(f"PASS exact first-trial states, {len(sizes)} sizes and {sum(sizes)} transitions")


if __name__ == "__main__":
    main()
