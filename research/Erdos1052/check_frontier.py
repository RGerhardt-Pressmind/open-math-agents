"""Exact necessary small primes for one repeated odd prime in a unitary perfect number.

Assume a = v2(n) is 2 mod 4, z is the only repeated odd prime, and e = v_z(n)
is a positive multiple of 32. This checker bounds only sufficiently large a.
All proof comparisons use rational arithmetic. Python 3.9+, standard library only.
"""
from fractions import Fraction
from functools import lru_cache
from math import isqrt

def prime_table(limit):
    table = bytearray(b'\x01') * (limit + 1)
    table[:2] = b'\x00\x00'
    for p in range(2, isqrt(limit) + 1):
        if table[p]:
            table[p*p::p] = b'\x00' * ((limit-p*p)//p+1)
    return table

def simple_children(p, z):
    """All odd prime factors of p+1 except z, with multiplicities."""
    n = p + 1
    for q in (2, z):
        while n % q == 0:
            n //= q
    divisors = []
    q = 3
    while q*q <= n:
        while n % q == 0:
            divisors.append(q)
            n //= q
        q += 2
    if n > 1:
        divisors.append(n)
    return divisors

def tail_for_leaves(z, cutoff, table):
    # B(p)=(p+1)/(p-1)=1/(1-x) at a leaf p=2^k z^j-1, x=2/(2^k z^j).
    # Product B <= 1/(1-sum x) follows from product(1-x) >= 1-sum x.
    kmax, jmax = 32, 12
    # Geometric tails k>kmax and j>jmax. Their overlap is harmless.
    loss = Fraction(2*z, (1 << kmax)*(z-1)) + Fraction(2, z**jmax*(z-1))
    for j in range(jmax+1):
        for k in range(1, kmax+1):
            p = (1 << k)*z**j - 1
            if p <= cutoff or p % 3 != 1 or (p < len(table) and not table[p]):
                continue
            loss += Fraction(2, p+1)
    assert loss < 1
    return 1/(1-loss)

def check(z, missing, cutoff=3000):
    table = prime_table(max(50000, cutoff*20))
    eligible = {3, 5}
    options = []
    for p in range(7, cutoff+1):
        if not table[p] or p == z or p == missing or p % 3 != 1:
            continue
        children = simple_children(p, z)
        keys = frozenset(children)
        if len(children) != len(keys) or keys & {3,5} or not keys <= eligible:
            continue
        eligible.add(p)
        options.append((p, keys))

    @lru_cache(None)
    def extension_bound(q):
        # First possible large parent of q, where q is the parent's least simple child.
        # A simple child <= cutoff outside eligible is impossible in this branch.
        start = ((cutoff+1)//q + 1)*q - 1
        for p in range(start, len(table), q):
            if not table[p] or p % 3 != 1 or p == z:
                continue
            children = simple_children(p, z)
            if (min(children) == q and len(set(children)) == len(children)
                    and not any(t in (3,5) or (t <= cutoff and t not in eligible)
                                for t in children)):
                return Fraction(p+1,p-1)
        return Fraction(len(table), len(table)-2)

    tail = tail_for_leaves(z, cutoff, table)
    worst = Fraction(0)
    tested = 0
    abundant_subtrees = 0
    def enumerate_profiles(i, present, supplied, lower):
        nonlocal worst, tested, abundant_subtrees
        if lower >= 2:
            abundant_subtrees += 1
            return
        if i == len(options):
            tested += 1
            bound = lower*tail
            for q in present-supplied:
                bound *= extension_bound(q)
            worst = max(worst, bound)
            return
        p, children = options[i]
        enumerate_profiles(i+1, present, supplied, lower)
        if children <= present and children.isdisjoint(supplied):
            enumerate_profiles(i+1, present | {p}, supplied | children,
                               lower*Fraction(p+1,p))

    # 5 | 2^a+1 and 3 | 5+1 already consume both simple denominator primes.
    enumerate_profiles(0, {3,5}, {3,5}, Fraction(8,5))
    with_z = worst*Fraction(z**32+1, z**32)
    assert with_z < 2
    a0 = next(a for a in range(1,65) if with_z*Fraction((1 << a)+1,1 << a) < 2)
    # Output an upward-rounded bound, displayed as an exact rational.
    upper_millionths = -(-with_z.numerator*1000000//with_z.denominator)
    print(f'z={z}, omitting {missing}: {tested} profiles, {abundant_subtrees} abundant subtrees, '
          f'upper before the 2-component <= {upper_millionths}/1000000, a >= {a0} impossible.')
    return a0

if __name__ == '__main__':
    for z,missing in ((11,241),(17,13)):
        check(z, missing)
