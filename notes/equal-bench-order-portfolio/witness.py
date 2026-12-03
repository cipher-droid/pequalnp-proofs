"""Independent tuple-by-tuple evaluator; compare induced subgraphs of the posted graph."""
from itertools import combinations, permutations
from pathlib import Path
import random
import sys


RULES = [line.split() for line in Path(__file__).with_name('candidate.rules').read_text().splitlines()]
RULES = [(op, int(a), int(b)) for op, a, b in RULES]


def adj(m, x, y):
    lo, hi = sorted((x, y))
    return lo != hi and (m >> (hi * (hi - 1) // 2 + lo)) & 1


def induced(m, vertices):
    return sum(1 << (j * (j-1)//2 + i) for j, v in enumerate(vertices) for i, u in enumerate(vertices[:j]) if adj(m, u, v))


def coloring(n, m):
    cols = []

    def go():
        if len(cols) == n:
            return tuple(cols)
        v = len(cols)
        for c in range(3):
            if all(c != old or not adj(m, u, v) for u, old in enumerate(cols)):
                cols.append(c)
                res = go()
                if res is not None:
                    return res
                cols.pop()
        return None

    return go()


def simulate(n, m, captured=None):
    def mask(p):
        return sum(1 << (x + n * y) for y in range(n) for x in range(n) if p(x, y))
    rows = [mask(lambda x, y: y == i) for i in range(n)]
    cols = [mask(lambda x, y: x == i) for i in range(n)]
    domain = (1 << (n*n)) - 1
    eq, gt, lt, E = (mask(p) for p in [lambda x,y:x==y,lambda x,y:x>y,lambda x,y:x<y,lambda x,y:adj(m,x,y)])
    t = 0
    prev = tuple([0] * (len(RULES) + 1))
    seen = {}
    total = len(RULES)*n*n
    while t < total:
        if prev in seen:
            if captured is not None:
                captured.append(prev)
                return prev[-1] == domain, (seen[prev], t-seen[prev])
            period = t - seen[prev]
            t += ((total-t)//period)*period
            if t == total:
                break
        if captured is not None:
            captured.append(prev)
        seen[prev] = t
        cur = [0]
        for op,a,b in RULES:
            if op == 'prev': v = prev[a]
            elif op == 'eq': v = domain if a == b else eq
            elif op == 'lt': v = 0 if a == b else lt if a==1 else gt
            elif op == 'E': v = 0 if a == b else E
            elif op == 'not': v = domain ^ cur[a]
            elif op == 'and': v = cur[a] & cur[b]
            elif op == 'or': v = cur[a] | cur[b]
            elif op == 'ex': v = sum(s for s in (rows if a==1 else cols) if s & cur[b])
            else: raise ValueError(op)
            cur.append(v)
        prev = tuple(cur)
        t += 1
    return prev[-1] == domain, len(seen)


def examine(n, m):
    answer, states = simulate(n, m)
    c = coloring(n,m)
    return answer, c, states


if __name__ == '__main__':
    known = 29701506797642
    yes, c, states = examine(10, known)
    print(f'posted n=10 mask={known} accepted={yes} coloring={c} states={states}', flush=True)
    assert c is not None and not yes
    rng = random.Random(7514)
    for n in (8, 9):
        seen_masks = set()
        for vs in combinations(range(10),n):
            for i in range(int(sys.argv[1]) if len(sys.argv)>1 else 1):
                order = vs if i == 0 else tuple(rng.sample(vs, n))
                m = induced(known, order)
                if m in seen_masks: continue
                seen_masks.add(m)
                accepted, c, states = examine(n,m)
                if not accepted:
                    assert c is not None
                    print(f'witness n={n} mask={m} coloring={c} order={order} states={states}', flush=True)
                    break
            else:
                continue
            break
        print(f'order={n} distinct masks examined={len(seen_masks)}', flush=True)
