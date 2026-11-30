"""Compare all recovered witness classes with direct integer enumeration for h=3..17."""
from collections import defaultdict
from fractions import Fraction
from math import ceil


def check(h):
    k = 2**h - 1
    rows = defaultdict(list)
    for x in range(h-1):
        a = 2**x
        for y in range(h-1):
            u = 2**y
            d = 4*a*u
            if (k+1) % d == 0:
                rows[-a*d % k].append((a,u,d))
    assert set(rows) == {(-2**j) % k for j in range(h)}
    for j in range(h):
        residue = (-2**j) % k
        p = residue + (2*k if residue % 2 else k)
        candidates = rows[residue]
        R = j if j >= 2 else j+h
        assert min(d for a,u,d in candidates) == 2**(1+ceil(R/2))
        assert len(candidates) == (h-j)//2+j//2
        if h % 2:
            assert len(candidates) == (h-1)//2
        expansions = set()
        for a,u,d in candidates:
            c = (k+1)//d
            g,rem = divmod(p+a*d,k)
            assert rem == 0
            b = c*g-a
            denominators = tuple(sorted((a*u*b,p*a*u*c,p*u*b*c)))
            assert sum(Fraction(1,t) for t in denominators) == Fraction(4,p)
            expansions.add(denominators)
        assert len(expansions) == (2 if 2 <= j <= h-2 else 1)
    return len(rows)


if __name__ == "__main__":
    total = sum(check(h) for h in range(3,18))
    print(f"Passed all {total} accepted residue classes for exponents 3 through 17.")
