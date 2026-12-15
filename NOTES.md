# Proof for review

Use the source definitions in TARGET.md. Fix positive integers n,k and real α,β ≥ 1. The candidate set may have any finite size at least k. Set p=n/k, q=⌈p⌉, t=⌈αp⌉. Across all instances of these sizes, (α,β)-AC implies a finite-factor PFC guarantee exactly when q=t. In that case β is optimal in the source pseudometric model.

If q=t every PFC coalition S is tested by AC. For any c outside W, AC gives ∑ d(v,W) ≤ β ∑ d(v,c), so some member satisfies the individual inequality. For β>1 use n distinct voter labels at coordinate zero, k committee members at β, and one extra candidate at 1. Every nonempty coalition has AC cost ratio β and no smaller PFC factor works. The case β=1 uses the convention factors are at least 1.

If q<t, fix any proposed finite factor γ≥1. Write R=(γ+1)n, and put k winners at w_j=R+jnR for 0≤j<k. Take C=W∪{0}. For i=0,...,n−1 put voter i at
* −(i+1) if i<q,
* (n+1)R+i+1 otherwise.

The second group can occur only if k≥2, and then (n+1)R=w_1. All voter points are distinct and different from the candidates since nR>n. The q left voters all pay R+i+1 > γ(i+1) because i+1≤n. They violate γ-PFC at c=0.

Against winners AC is automatic. Against 0 let Δ_i=d(i,W)−d(i,0). The left voters have Δ_i=R. Each other voter has Δ_i≤−(n+1)R by using w_1. Any tested S has >q members, so contains one such voter. Even allowing every other member excess R gives ∑Δ_i ≤ (|S|−1)R−(n+1)R ≤ −2R. This proves (α,1)-AC and hence (α,β)-AC. If t>n the test is vacuous. In particular n=4,k=2 gives q=2 and t=3 or 4 for every 1<α<2, so the answer is negative throughout the requested interval with nonvacuous tests.

One can instead co-locate the first q voters at zero, preserving their excess and defeating all finite factors at once in a single pseudometric. For fixed α>1 and k=2 the same construction works nonvacuously at every even n when α≤2. Hence the separation does not rely on a small population.
