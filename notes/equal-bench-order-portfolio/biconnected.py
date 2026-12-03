"""Deterministic search for a two-order rejection without an articulation vertex."""
from itertools import combinations

from find_reflection import paired_bit, valid
from witness import adj, simulate


N = 12
BASE = 32284068222599190858
COLORS = (0,1,1,1,2,0,0,2,1,1,1,0)


def reaches_after_deletion(mask, skip):
    available = set(range(N)) - {skip}
    seen = {min(available)}
    pending = list(seen)
    while pending:
        u = pending.pop()
        neighbors = {v for v in available-seen if adj(mask,u,v)}
        seen.update(neighbors)
        pending.extend(neighbors)
    return seen == available


def main():
    assert valid(N,BASE,COLORS)
    options = sorted({paired_bit(N,i,j) for i,j in combinations(range(N),2)
        if COLORS[i] != COLORS[j] and COLORS[N-1-i] != COLORS[N-1-j] and not adj(BASE,i,j)})
    attempted = tested = 0
    for k in range(1,4):
        for add in combinations(options,k):
            m=BASE
            for orbit in add:
                m |= orbit
            attempted += 1
            if not all(reaches_after_deletion(m,v) for v in range(N)):
                continue
            tested += 1
            assert valid(N,m,COLORS)
            answer, states = simulate(N,m)
            if not answer:
                print(f'biconnected mask={m} edges={m.bit_count()} added_orbits={k} tried={attempted} biconnected_tested={tested} states={states} coloring={COLORS}')
                return
    print(f'no witness tried={attempted} biconnected_tested={tested}')


if __name__=='__main__':
    main()
