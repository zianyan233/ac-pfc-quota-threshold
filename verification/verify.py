#!/usr/bin/env python3
"""Exact verification from coordinates. No search for instances.

An affine pair (a,b) denotes a+b*u with u=gamma-1 >= 0. Any time
a sign or nearest winner is needed it must hold on the entire ray.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations
from math import ceil


def check(ok, reason):
    if not ok:
        raise AssertionError(reason)


@dataclass(frozen=True)
class Aff:
    a: int
    b: int = 0

    def __add__(self, y):
        return Aff(self.a + y.a, self.b + y.b)

    def __sub__(self, y):
        return Aff(self.a - y.a, self.b - y.b)

    def scale(self, m):
        return Aff(m * self.a, m * self.b)

    def nonneg(self):
        return self.a >= 0 and self.b >= 0

    def positive(self):
        return self.a > 0 and self.b >= 0

    def __str__(self):
        return f"{self.a}{self.b:+}u"


zero = Aff(0)
gamma = Aff(1, 1)


def dist(x, y):
    z = x - y
    if z.nonneg():
        return z
    check((zero - z).nonneg(), "distance changes sign")
    return zero - z


def nearest(x, winners):
    ds = [dist(x, w) for w in winners]
    best = min(ds, key=lambda d: (d.a, d.b))
    check(all((d - best).nonneg() for d in ds), "nearest changes")
    return best


def verify(n, k, t, *, colocate=False, verbose=False):
    q = ceil(F(n, k))
    check(q < t, "cutoffs must differ")
    r = (gamma + Aff(1)).scale(n) if not colocate else Aff(2 * n)
    winners = [r.scale(1 + j*n) for j in range(k)]
    candidates = [zero] + winners
    left = [zero if colocate else Aff(-i-1) for i in range(q)]
    voters = left + [r.scale(n+1) + Aff(i+1) for i in range(q, n)]
    if not colocate:
        for x, y in combinations(candidates + voters, 2):
            check(dist(x, y).positive(), "points must be distinct")
    costs = [nearest(x, winners) for x in voters]
    margins = []
    for i in range(q):
        d = dist(voters[i], zero)
        check(d.b == 0, "challenger distance must be constant")
        margin = costs[i] - gamma.scale(d.a)
        check(margin.positive(), "failed to refute PFC")
        margins.append(str(margin))
    if verbose:
        print(f"n={n} k={k} q={q} t={t} co-located={colocate}")
        print("  PFC margins at 0 for the first q voters:", *margins)
    groups = 0
    for size in range(t, n+1):
        for group in combinations(range(n), size):
            groups += 1
            cost = sum((costs[i] for i in group), zero)
            slacks = [sum((dist(voters[i], c) for i in group), zero) - cost
                      for c in candidates]
            check(all(s.nonneg() for s in slacks), (group, slacks))
            if verbose:
                print("  S=" + str(group), "candidate slacks:", *map(str, slacks))
    return groups


def main():
    print("u = gamma - 1 >= 0. Each slack is candidate cost minus committee cost.")
    print("n=4, k=2. Candidate order: 0, R, 5R. Voter indices start at 0.")
    # t = ceil(2*alpha). Exact interval endpoints include alpha = 3/2.
    for t in (3, 4):
        lo, hi = F(t-1, 2), F(t, 2)
        print(f"alpha in ({lo}, {hi}]")
        for co in (False, True):
            groups = verify(4, 2, t, colocate=co, verbose=True)
            check(groups == (5 if t == 3 else 1), "coalition count")
    print("Additional boundary checks")
    for n, k, alpha in [(7, 3, F(9, 7)), (7, 3, F(13, 10)), (8, 2, F(101, 100)),
                        (3, 5, F(7, 4)), (4, 1, F(5, 4)), (1, 1, F(3, 2))]:
        q, t = ceil(F(n, k)), ceil(alpha * F(n, k))
        if t > q:
            groups = verify(n, k, t)
            print(f"  n={n} k={k} alpha={alpha} q={q} t={t} AC groups={groups}")
        else:
            check(t == q, "quota order")
            beta = F(7, 3)
            # The endpoint example in Quota.sharp uses the same nearest
            # distance as co-location of all winners at beta.
            voters = [F(0)] * n
            winners = [beta + j * n * beta for j in range(k)]
            outside = F(1)
            costs = [min(abs(v - w) for w in winners) for v in voters]
            for size in range(q, n+1):
                for group in combinations(range(n), size):
                    best = min(sum(abs(voters[i] - c) for i in group)
                               for c in winners + [outside])
                    check(sum(costs[i] for i in group) == beta * best, "AC equality")
                    check(all(costs[i] / abs(voters[i] - outside) == beta
                              for i in group), "individual ratio")
            print(f"  n={n} k={k} alpha={alpha} q=t={q} tight beta={beta}")
    print("PASS. Every displayed affine inequality holds for all real gamma >= 1.")


if __name__ == "__main__":
    main()
