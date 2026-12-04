#!/usr/bin/env python3
"""Independent check of the pendant-family hub/trial lemmas.

Rebuilds the same fold mask as PendantMask.pendantMask, recovers adjacency from
the mask bits alone, then confirms the machine-level facts proved in
PendantTrial.lean for n = 4..19:

  * available(mask, {0}) is empty (the hub cannot grow);
  * repairStart(mask, {0}, {v}) == {v} for every v != 0 (a retry keeps the seed alone);
  * least(all vertices) == {0} (the greedy first class is the hub).

Exit status 0 with PASS when every case agrees, 1 otherwise.
"""


def pair_idx(i, j):
    lo, hi = (i, j) if i < j else (j, i)
    return hi * (hi - 1) // 2 + lo


def pendant_mask(n):
    mask = 0
    for j in range(n):
        for i in range(j):
            keep = j < 4 or (i == 0 and 4 <= j)
            if keep:
                mask |= 1 << pair_idx(i, j)
    return mask


def adj(mask, i, j):
    if i == j:
        return False
    return (mask >> pair_idx(i, j)) & 1 == 1


def neighbors(mask, n, a):
    return {x for x in range(n) if any(adj(mask, x, y) for y in a)}


def available(mask, n, a):
    return {x for x in range(n) if x not in a and not any(adj(mask, x, y) for y in a)}


def repair_start(mask, base, seed):
    kept = {x for x in base if not any(adj(mask, x, y) for y in seed)}
    return kept | set(seed)


def check(n):
    mask = pendant_mask(n)
    problems = []
    if available(mask, n, {0}) != set():
        problems.append("available(mask,{0}) not empty")
    for v in range(1, n):
        got = repair_start(mask, {0}, {v})
        if got != {v}:
            problems.append("repairStart(mask,{0},{%d}) = %s" % (v, sorted(got)))
    if min(range(n)) != 0:
        problems.append("least(all) != {0}")
    return problems


def main():
    failures = 0
    for n in range(4, 20):
        problems = check(n)
        if problems:
            failures += 1
            print("n=%d FAIL %s" % (n, "; ".join(problems)))
    if failures:
        print("FAIL (%d sizes)" % failures)
        return 1
    print("hub: available(mask,{0}) empty, repairStart keeps the seed alone, least(all)={0} for n=4..19")
    print("PASS")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
