# Independent adversarial proof review

**Verdict.** I found no unresolved mathematical gap in the proof in [NOTES.md](NOTES.md). The answer to the [locked question](TARGET.md) is negative for every real $1<\alpha<2$, even at $\beta=1$ with a nonempty family of AC tests. The fixed-size classification and its tight factor also hold with the quantifiers below.

I conducted this review as an independent AI referee. It carries no human endorsement. My assessment covers the mathematical proof and its correspondence to the question. It does not certify priority or audit the code.

## Source and scope

I checked the [AAMAS 2026 proceedings paper by Kalayci and Kempe](https://www.ifaamas.org/Proceedings/aamas2026/pdfs/VKHN5660.pdf), §§2–2.2, pp. 784–785, and §5, p. 789. The PDF digest agrees with the one recorded in TARGET.md. The question concerns single representation. Theorem 4.10 treats $\alpha=1$, and the discussion of Example 4.5 covers $\alpha\ge2$.

The sets of voters and candidates are finite and may overlap. They need not coincide. Section 2.1 allows distinct labels at distance zero. Definition 1 tests every coalition of size at least $n/k$ against every unselected candidate, with a potentially different witness voter for each pair. Definition 3 tests every coalition of size at least $\alpha n/k$ against the minimum **total** cost of one candidate from all of $C$. This minimum differs from summing individual minima. The committee cost itself uses individual minima over $W$.

I read the stronger claim as fixing positive integers $n,k$ and real approximation parameters $\alpha,\beta\ge1$, while allowing all finite candidate sets admitting a size-$k$ committee. If restricted to $|C|=k$, there would be no PFC challenger. The examples use $|C|=k+1$.

## Attempts to break the proof

**Rounding and a missing witness.** Let $q=\lceil n/k\rceil$ and $t=\lceil\alpha n/k\rceil$. The two weak size inequalities are exactly the integer cutoffs $q,t$, with $1\le q\le n$ and $q\le t$. For $q=t$, fix any eligible $S$ and outsider $c$. If every member failed the PFC test at factor $\beta$, summing the strict inequalities over the nonempty finite set $S$ would contradict AC, since the minimum total candidate cost is at most the cost of $c$. This works even if that cost is zero. A fractional quota can genuinely give equality for $\alpha>1$. For example $n=3,k=2,\alpha=4/3$ gives $q=t=2$.

**Could a smaller factor work?** With all voter labels at zero, $k$ selected labels at $\beta>1$, and a challenger at $1$, every nonempty coalition pays $\beta |S|$ and the best single candidate costs $|S|$. Every voter fails against this challenger at each smaller factor. In particular the grand coalition is eligible for PFC. At $\beta=1$, Definition 1 itself precludes a smaller factor.

**Geometry and strict failure.** For $q<t$, fix an arbitrary finite $\gamma\ge1$ and set $R=(\gamma+1)n$. The winners start at $R$ and have spacing $nR>n$. Each negative voter at $-a$, $1\le a\le q$, has nearest winner $R$. Its margin over the PFC bound at the outsider $0$ is

$$
R+a-\gamma a\ \ge\ R-(\gamma-1)n=2n>0.
$$

The $q$ negative voters therefore suffice. Any remaining voter lies strictly to the right of the second winner $w_1=(n+1)R$ by a distinct offset of at most $n$, strictly less than the winner spacing. No positions coincide, so absolute distance gives a genuine metric.

**Strongest AC challenge.** Every selected candidate bounds the committee cost term by term. Only the outsider $0$ needs a separate check. In an eligible coalition let $a$ count negative voters and $b$ the others. Since $a\le q<t\le a+b$, we have $b\ge1$ and $a\le n-1$. Relative to $0$, a negative voter adds $R$ in committee cost. Any other voter saves at least $w_1$ by using the second winner, regardless of which winner is nearest. The total excess is at most

$$
 aR-b(n+1)R \ \le\ (n-1)R-(n+1)R=-2R.
$$

This handles every eligible coalition, including one with only a single voter on the right. The comparison against every candidate proves AC at factor one, hence at every $\beta\ge1$.

**Boundary cases.** If $k=1$, then $q=n$, so $q<t$ makes AC vacuous and there is no use of a nonexistent second winner. The same reasoning applies when $n=1$ and $q<t$. In general $t>n$ leaves no AC test. When $k>n$, $q=1$ and equality holds precisely for $\alpha\le k/n$. Above that boundary the construction works with a single negative voter.

**Quantifier order and nonvacuity.** The distinct-point metric may depend on the proposed factor $\gamma$. This refutes any uniform finite bound even at fixed $n,k,\alpha,\beta$ when $q<t$. For one pseudometric defeating all finite factors simultaneously, fix $R=2n$ and move the $q$ negative voter labels to $0$. Their excess stays $R$, and each has zero challenger distance and positive committee distance. Finally $n=4,k=2$ gives $q=2$ and $t=3$ for $1<\alpha\le3/2$, then $t=4$ for $3/2<\alpha<2$. The grand coalition always undergoes the AC test. More generally every positive even $n$ with $k=2$ gives $q<t\le n$ throughout the requested interval.
