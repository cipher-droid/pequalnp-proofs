"""Controlled connected variants of the reflection-fixed 12-vertex witness."""
from itertools import combinations, permutations

from find_reflection import paired_bit, pin, valid
from witness import adj, coloring, induced, simulate


N = 12
DISJOINT = 32284067123079174474


def connected(mask):
    pending, seen = [0], {0}
    while pending:
        u = pending.pop()
        for v in range(N):
            if adj(mask,u,v) and v not in seen:
                seen.add(v)
                pending.append(v)
    return len(seen) == N


def main():
    first = coloring(6,22858)
    assert first is not None
    symmetric_colors = first + first[::-1]
    assert valid(N,DISJOINT,symmetric_colors) and not connected(DISJOINT)
    options = sorted({paired_bit(N,i,j) for i in range(6) for j in range(6,N)
        if symmetric_colors[i] != symmetric_colors[j]})
    cases = {}
    for p in permutations(range(3)):
        cols = first + tuple(p[c] for c in first[::-1])
        for i in range(6):
            j=N-1-i
            if cols[i] != cols[j]:
                cases.setdefault(DISJOINT | pin(i,j), (cols, f'bridge {i}-{j}'))
    for k in (1,2):
        for add in combinations(options,k):
            m=DISJOINT
            for e in add:
                m |= e
            cases.setdefault(m, (symmetric_colors, f'{k} mirrored cross-edge orbit(s)'))
    misses = []
    for m,(cols, kind) in cases.items():
        assert valid(N,m,cols) and connected(m)
        out,states = simulate(N,m)
        if not out:
            misses.append((m,cols,kind,states))
    print(f'connected reflection-fixed graphs checked={len(cases)} two-order misses={len(misses)}')
    if misses:
        for m,cols,kind,states in misses:
            bridges = [(u,v) for u,v in combinations(range(N),2) if adj(m,u,v) and not connected(m & ~pin(u,v))]
            print(f'mask={m} edges={m.bit_count()} construction={kind} coloring={cols} states={states} bridges={bridges}')
        m, _, _, _ = misses[0]
        success = []
        for k in range(N):
            order= tuple(range(k,N)) + tuple(range(k))
            new = induced(m,order)
            if simulate(N,new)[0]:
                success.append((k,new))
        print(f'accepting rotations={success}')


if __name__=='__main__':
    main()
