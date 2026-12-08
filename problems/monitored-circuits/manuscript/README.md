# Long-range monitored circuits

This folder contains the manuscript (`monitored-circuits.pdf`, compiled from `monitored-circuits.tex`) and four Python scripts. No proof in the manuscript depends on a computer calculation, so the scripts are not needed to follow it; instead, they confirm several of its statements independently, in exact integer and rational arithmetic. The manuscript describes them in its appendix on numerical checks (label `app:numerics`), and the table below says what each one checks and what it needs:

| Script | Needs | Time | What it checks |
| --- | --- | --- | --- |
| `gatelaw.py` | numpy | 2 s | the single-gate law of Lemma `lem:ac:gate-law`, by enumerating Sp(4, F₂) |
| `clifford_checks.py` | standard library | 45 s | the two-qubit Clifford group: its order, the gate law for every element, and the counts of Lemmas `lem:ac:clifford-product`, `lem:ac:bell`, `lem:rz:fifth` |
| `clifford_weak_margins.py` | standard library | under 1 s | the decimal inequalities of Section `sec:ac:clifford-weak` |
| `toric_margins.py` | standard library | under 1 s | the rational bounds in the proof of Corollary `cor:rz:toric-compare` |

To run a script, call it from this folder; `python3 -I -B clifford_checks.py`, for example, ends by printing `all checks passed`. If one of the checks fails, the script stops with an error at that point.

In the table, statements are named by their LaTeX labels. You can find one by searching `monitored-circuits.tex` for its label, say `\label{lem:ac:gate-law}`.
