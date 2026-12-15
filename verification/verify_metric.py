"""Exact spot checks for the paper's distinct-point sharpness perturbation."""
from fractions import Fraction as F
from itertools import combinations

checks = 0
for n in range(1, 11):
    for k in range(1, 9):
        q = (n + k - 1) // k
        for gamma, beta in [(F(1), F(5, 4)), (F(8, 5), F(13, 7)),
                            (F(2), F(3)), (F(7), F(19, 2))]:
            mid = (gamma + beta) / 2
            eps = min(F(1, 10), (beta-mid)/(4*(1+beta)),
                      (mid-gamma)/(4*(1+gamma)), (mid-1)/10)
            voters = [i*eps/(n+1) for i in range(1, n+1)]
            winners = [mid+j*eps/(k+1) for j in range(1, k+1)]
            assert len(set(voters+winners+[F(1)])) == n+k+1
            costs = {v: min(abs(v-w) for w in winners) for v in voters}
            assert all(costs[v] > gamma*abs(v-1) for v in voters[:q])
            for m in range(q, n+1):
                for subset in combinations(voters, m):
                    lhs = sum(costs[v] for v in subset)
                    assert all(lhs < beta*sum(abs(v-c) for v in subset)
                               for c in winners+[F(1)])
                    checks += 1
print('PASS: distinct-point perturbation exact stress cases:', checks)
