STATUS: SOLVED

**The Exact Quota Threshold for Proportionally Fair Clustering**  
Suggested repository slug — `ac-pfc-quota-threshold`

Yusuf Hakan Kalayci and David Kempe, [*Relationships and Connections between Definitions of Metric Proportional Representation*](https://www.ifaamas.org/Proceedings/aamas2026/pdfs/VKHN5660.pdf#page=8), AAMAS 2026, §5, p. 789, first unnumbered open question. See [TARGET.md](TARGET.md) for the statement and search scope through 15 December 2026. No prior answer was located. The search cannot certify priority.

**Conclusion.** For every real 1 < α < 2, even (α,1)-AC fails to imply any finite PFC approximation. Four voters and two winners suffice, with a nonvacuous AC test. For fixed positive n,k and real α,β ≥ 1, over arbitrary finite candidate sets admitting k winners, a uniform finite factor exists exactly when ⌈n/k⌉ = ⌈αn/k⌉. The optimal factor then equals β. If the thresholds differ, distinct real-line points suffice for arbitrarily large losses.

**Verification.** [Proof](paper/main.pdf) · [Independent AI referee report](REVIEW.md) · [Exact Python output](verification/verify.log) · [Lean audit](lean/build.log)

The referee found no unresolved mathematical gap. Lean 4.33.1 with Mathlib v4.33.1 built successfully with zero errors and no proof placeholders. The seven audited results in [Quota.lean](lean/Quota.lean) depend only on `propext`, `Classical.choice`, and `Quot.sound`. The formalization covers the threshold, sharpness, and the metric cost inequalities. The paper gives the separate point-distinctness argument. The four-voter Python check covers every real proposed factor by exact affine arithmetic.

Run from the repository root with elan, Python 3.10+ and pdfLaTeX.

```bash
set -eo pipefail
python3 verification/verify.py | diff -u verification/verify.log -
lean/locked.sh lake exe cache get $(awk '$1 == "import" {print $2}' lean/Quota.lean)
lean/locked.sh bash -ec 'lean --version; lake build' 2>&1 | tee lean/build.log
(cd paper && pdflatex -halt-on-error main.tex && pdflatex -halt-on-error main.tex)
```
