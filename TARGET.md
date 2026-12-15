# Locked target • 15 December 2026

Yusuf Hakan Kalayci and David Kempe, [*Relationships and Connections between Definitions of Metric Proportional Representation*](https://www.ifaamas.org/Proceedings/aamas2026/pdfs/VKHN5660.pdf), AAMAS 2026, pp. 782–790, [DOI 10.65109/VKHN5660](https://doi.org/10.65109/VKHN5660). Section 5, p. 789, first open question (unnumbered). The verbatim question clause reads

> whether AC in this intermediate range implies any approximate PFC guarantee is left open.

The preceding text specifies **α ∈ (1, 2)**. The target is the single-representation implication only. Theorem 4.10 handles α = 1. Example 4.5 gives a separation for α ≥ 2.

## Parameters checked against §§2–2.2

Finite voter and candidate sets V,C in a common pseudometric may overlap. For W ⊆ C of size k and n = |V|, write p = n/k and d(v,W) for nearest-member distance.

* Definition 3 requires the sum of d(v,W) over every S ⊆ V of size at least αp to be at most β times the minimum total distance from S to any one candidate in C.
* Definition 1 at factor γ ≥ 1 requires for every S ⊆ V with |S| ≥ p and every c ∈ C ∖ W some v ∈ S with d(v,W) ≤ γ d(v,c).

Decide for every real α in the stated interval whether (α,β)-AC forces a finite PFC approximation, allowing dependence on α and β. Include the strongest cost test β = 1.

## Prior-work and overlap check

The [proceedings PDF](https://www.ifaamas.org/Proceedings/aamas2026/pdfs/VKHN5660.pdf) has SHA-256
`5b72f618c349732d34e69d4915e2a3c37ff64aeb4c3749aed0a304dedcefb138`.
Checked the [first author's publication list](https://yhkalayci.github.io/), [OpenAlex citing works](https://api.openalex.org/works?filter=cites:W7162249615), web and arXiv-indexed results by title, authors, “approximate core”, “proportionally fair clustering”, “PFC”, “AC”, and separation/threshold terms through 2026-12-15. The [earlier AAAI paper](https://arxiv.org/abs/2312.10369) studies a different representation guarantee. [Dynamic consistent clustering](https://arxiv.org/abs/2612.10239) concerns updates. GitHub searches by the DOI suffix, “metric proportional representation”, and the paired fairness terms returned proceedings data, bibliographic material and unrelated hits. No resolution located. Index coverage and unpublished work cannot be certified.

Checked all 122 entries of the supplied existing_repos.txt and the six listed lanes. This question concerns a logical implication for nearest-member costs in metric committee selection. It is distinct from non-centroid core auditing, voting distortion, the other listed repositories, and lanes 01–06.
