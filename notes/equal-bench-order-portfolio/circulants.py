"""A connected, 3-colorable test that defeats all rotations and reflections."""
from functools import reduce
from itertools import combinations
from math import gcd

from witness import adj, induced, simulate


def circulate(n, steps):
    return sum(1 << (j * (j-1)//2 + i) for j in range(n) for i in range(j)
        if min(j-i, n-(j-i)) in steps)


def main():
    seen = set()
    checked = 0
    for n in range(9,34):
        for k in (2,3):
            if n % k:
                continue
            pool = [d for d in range(1,n//2+1) if d % k]
            for size in range(1,len(pool)+1):
                for steps in combinations(pool,size):
                    if (n,steps) in seen or reduce(gcd,(n,*steps)) != 1:
                        continue
                    seen.add((n,steps))
                    checked += 1
                    mask = circulate(n,steps)
                    answer, states = simulate(n,mask)
                    if answer:
                        continue
                    assert all((u % k) != (v % k) for u,v in combinations(range(n),2) if adj(mask,u,v))
                    for shift in range(n):
                        for direction in (-1,1):
                            order = tuple((shift+direction*i) % n for i in range(n))
                            assert induced(mask,order) == mask
                    print(f'dihedral-fixed connected rejection n={n} mask={mask} steps={steps} checked={checked} states={states} color(i)=i%{k}')
                    return
    print(f'No rejection in {checked} connected modulo-colored circulants.')


if __name__=='__main__':
    main()
