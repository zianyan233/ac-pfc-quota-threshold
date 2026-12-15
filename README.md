# The Exact Quota Threshold for Proportionally Fair Clustering

**Yuanhongde Wang** · [ORCID](https://orcid.org/0009-0002-0915-1481) · [Paper](paper/main.pdf) · [TeX source](paper/main.tex)

[Kalayci and Kempe, AAMAS 2026, §5](https://www.ifaamas.org/Proceedings/aamas2026/pdfs/VKHN5660.pdf#page=8) ask whether the approximate core (AC) implies any finite approximation to proportionally fair clustering (PFC) for $1<\alpha<2$.

**No.** Four voters and two winners suffice, even with core cost factor $\beta=1$. A single example works throughout the interval.

## The four voters

On the real line, choose winners at 8 and 40 and leave the candidate at 0 unselected. The source allows two voter labels at the same point.

| Voter position | 0 | 0 | 43 | 44 |
| --- | ---: | ---: | ---: | ---: |
| Distance to nearest winner | 8 | 8 | 3 | 4 |
| Distance to candidate 0 | 0 | 0 | 43 | 44 |
| Difference | +8 | +8 | −40 | −40 |

PFC tests the two voters at 0. Each pays 8 against a challenger cost of 0, so no finite factor works. AC tests groups of at least three voters. Each such group has at least one saving of 40 against the challenger, covering both losses of 8. Each winner separately bounds the committee cost for every voter.

## Exact threshold

Fix positive voter and committee counts $n,k$ and real $\alpha,\beta\ge1$. Allow all finite candidate sets with at least $k$ members. A uniform finite PFC guarantee follows from $(\alpha,\beta)$-AC exactly when

$$
\left\lceil \frac{n}{k}\right\rceil =
\left\lceil \frac{\alpha n}{k}\right\rceil .
$$

* When the cutoffs agree, the best factor is $\beta$. Summing strict PFC violations would contradict AC on that same group.
* When they differ, for every proposed factor there is a counterexample with all voters and candidates at distinct positions on the line. Just one candidate outside the committee suffices.

See [the locked question and search record](TARGET.md), [proof notes](NOTES.md), and [independent AI referee report](REVIEW.md). This is an independent preprint. The source citation identifies the question.

## Reproduction

From the repository root, run the exact Python checker with Python 3.10 or later. It has no third-party dependencies.

```sh
python3 verification/verify.py | diff -u verification/verify.log -
```

The checker uses affine functions of $u=\gamma-1\ge0$. It checks every eligible group and candidate for the four-voter family, including the co-located version, and exercises additional boundary cases. [Saved output](verification/verify.log)

Install Lean through elan. The project pins Lean and Mathlib v4.33.1. The first command downloads the dependency cache for the imports. The second builds the development and prints the axiom audit. Both commands take the shared WSL lock.

```sh
lean/locked.sh lake exe cache get $(awk '$1 == "import" {print $2}' lean/Quota.lean)
lean/locked.sh bash -ec 'lean --version; lake build'
```

[Lean source](lean/Quota.lean) · [Build and audit log](lean/build.log)

| Theorem in namespace `Quota` | Scope |
| --- | --- |
| `eligible`, `tested` | Integer rounding and nonvacuity on the requested interval |
| `transfer` | Summation argument for arbitrary voter-to-candidate costs |
| `separation`, `intermediate` | Counterexamples for unequal thresholds and the four-voter specialization |
| `classification`, `sharp` | Equivalence on the line and optimality of the cost factor |

Lean uses voter indices, real coordinates and a finite minimum over winners. It compares with every candidate, equivalently with the best single candidate. The paper proves that the displayed counterexamples have distinct positions. The supplemental co-located example is checked in Python.

To rebuild the paper, run the following with pdfLaTeX.

```sh
cd paper
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
```

[MIT license](LICENSE) · [Citation metadata](CITATION.cff)
