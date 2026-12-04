"""Cross-check the Lean `PendantMask` mask and adjacency against the intended family.

The family is `K4` on vertices 0..3 with every vertex `v >= 4` a leaf attached to
vertex 0. `pendant_mask` mirrors the Lean `pendantMask` fold over triangle-indexed
pairs; `pendant_clique` builds the same graph straight from its edge list.
"""

from itertools import combinations


def pair_idx(u: int, v: int) -> int:
    lo, hi = min(u, v), max(u, v)
    return hi * (hi - 1) // 2 + lo


def pairs(n: int) -> list[tuple[int, int]]:
    return [(i, j) for j in range(n) for i in range(j)]


def pendant_mask(n: int) -> int:
    """The Lean-style fold: keep pair (i, j), i < j, when j < 4 or i == 0 and 4 <= j."""
    acc = 0
    for (i, j) in pairs(n):
        if j < 4 or (i == 0 and 4 <= j):
            acc |= 1 << pair_idx(i, j)
    return acc


def pendant_clique(n: int) -> int:
    """K4 on 0..3 plus a leaf at 0 for every other vertex."""
    edges = (*combinations(range(4), 2), *((0, v) for v in range(4, n)))
    return sum(1 << (v * (v - 1) // 2 + u) for u, v in edges)


def adj(m: int, u: int, v: int) -> bool:
    return u != v and ((m >> pair_idx(u, v)) & 1) == 1


def wanted(i: int, j: int) -> bool:
    return i != j and ((i < 4 and j < 4) or (i == 0 and j >= 4) or (j == 0 and i >= 4))


def main() -> None:
    for n in range(4, 30):
        assert pendant_mask(n) == pendant_clique(n), (n, pendant_mask(n), pendant_clique(n))
    print("mask: fold matches the K4-plus-leaves edge list for n=4..29")

    for n in range(0, 20):
        m = pendant_mask(n)
        for i in range(n):
            for j in range(n):
                assert adj(m, i, j) == wanted(i, j), (n, i, j)
    print("adjacency: closed form matches for every pair below n on n=0..19")

    print("PASS")


if __name__ == "__main__":
    main()
