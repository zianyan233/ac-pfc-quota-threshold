# Verification scope

The original open question in AAMAS 2026 §5 has a negative answer. The manuscript additionally characterizes the fixed-size threshold and addresses the distinct-point interpretation. Lean proves the rounded-quota transfer and arithmetic and metric-witness parts in seven checked declarations; the distinct perturbation argument is in the paper. See [axioms](lean/axioms.log).

From repository root:

`python3 -I -B verification/verify.py`
`python3 -I -B verification/verify_metric.py` checks exact distinct-point perturbations.

`(cd lean && lake exe cache get)`

`bash lean/verify.sh`

`(cd paper && pdflatex -halt-on-error main.tex && pdflatex -halt-on-error main.tex)`
