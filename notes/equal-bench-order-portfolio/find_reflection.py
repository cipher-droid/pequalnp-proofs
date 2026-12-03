"""Find a 3-colorable graph fixed by reversal that the template rejects."""
from itertools import combinations
from pathlib import Path
import random
import sys

from witness import adj, coloring, induced, simulate


WITNESSES = ((9, 58046486794), (10, 29701506797642))


def reflect(n, i):
    return n - 1 - i


def pin(i, j):
    i, j = sorted((i, j))
    return 1 << (j * (j-1) // 2 + i)


def paired_bit(n, i, j):
    return pin(i,j) | pin(reflect(n,i),reflect(n,j))


def seed_graph(k, m, middle=False):
    n = 2*k + middle
    first = coloring(k,m)
    assert first is not None
    cols = first + ((0,) if middle else ()) + first[::-1]
    out = 0
    for i,j in combinations(range(k), 2):
        if adj(m,i,j):
            out |= paired_bit(n,i,j)
    return n, out, cols


def valid(n,m,cols):
    return induced(m, tuple(range(n-1,-1,-1))) == m and all(
        cols[i] != cols[j] for i,j in combinations(range(n),2) if adj(m,i,j))


def minimize(n,m,c):
    changed = True
    while changed:
        changed = False
        for i in range((n+1)//2):
            keep = tuple(j for j in range(n) if j not in (i,reflect(n,i)))
            z=induced(m,keep)
            if len(keep)>0 and not simulate(len(keep),z)[0]:
                n,m,c=len(keep),z,tuple(c[j] for j in keep)
                changed=True
                break
    for i,j in list(combinations(range(n),2)):
        if adj(m,i,j):
            z=m & ~paired_bit(n,i,j)
            if not simulate(n,z)[0]:
                m=z
    assert valid(n,m,c)
    return n,m,c


def main(samples):
    rng=random.Random(7726)
    count=0
    for k,mask in WITNESSES:
        for center in (False,True):
            n, template, colors=seed_graph(k,mask,center)
            options=sorted({paired_bit(n,i,j) for i in range(k) for j in range(k,n)
                if colors[i]!=colors[j]})
            for idx in range(samples+1):
                m=template
                d=0 if idx==0 else rng.uniform(.04,.96)
                for bit in options:
                    if rng.random() < d:
                        m |= bit
                assert valid(n,m,colors)
                count+=1
                a,steps=simulate(n,m)
                if not a:
                    print(f'rejected n={n} mask={m} coloring={colors} states={steps} after={count}',flush=True)
                    order,bits,cols=minimize(n,m,colors)
                    print(f'minimized n={order} mask={bits} coloring={cols} edges={bits.bit_count()} states={simulate(order,bits)[1]}',flush=True)
                    return
    print(f'No reflection-fixed rejection among {count} constructed graphs.',flush=True)


if __name__=='__main__':
    main(int(sys.argv[1]) if len(sys.argv)>1 else 100)
