# Edge-spin resonances in the open Ising chain

This folder contains the manuscript (`edge-spin-resonances.pdf`, compiled from `edge-spin-resonances.tex`) and the Python scripts that carry out its computer-assisted checks. Theorem A of the manuscript has also been proved in Lean, and that project is in [`../lean`](../lean).

The scripts are described in the manuscript's section "Comparison with the literature and numerical checks", in the paragraph "Computations used in the proofs". Each of them is run from this folder, for example

```sh
python3 -I -B exact_constants.py
```

and since every check is written as an assertion, a script stops with an error as soon as one of them fails. The table below says what each script checks, what it needs and roughly how long it takes; for `certify_edge_half.py`, the time is the estimate given in its docstring.

| Script | Needs | Time | What it checks |
| --- | --- | --- | --- |
| `exact_constants.py` | standard library | 5 s | the constants of Sections 6, 7 and 12: Lemma 6.6, the proof of Theorem D, the remark after the proof of Theorem E(a), Lemma 7.2, Theorem F(a), Proposition 12.24 |
| `edge_moments.py` | numpy; macOS or Linux (it uses the `resource` module) | 15 s | the moments of Lemma 6.12 |
| `weak_field_checks.py` | standard library | under 1 s | the inequalities of Lemma 6.14, Propositions 6.15 and 6.16 and the proof of Theorem E(a) |
| `certify_f0_half.py` | standard library | 10 s | Proposition 10.39 and Corollary 10.40, in exact integer arithmetic: an independent check of the absorption at x₀ = 1/2 (Theorem I(c) rests on `certify_edge_half.py` instead) |
| `moments_exact.py` | standard library | 1 s | the moments of Lemma 10.23; `MOMENT_DEG=10 python3 moments_exact.py 7 40` prints them for k = 7 and 40 |
| `certify_edge_half.py` | [python-flint](https://github.com/flintlib/python-flint) 0.9 | 24 min | Proposition 10.42 and with it Theorem I(c), in ball arithmetic; run as `PROFILE=B python3 certify_edge_half.py` |
| `edge_widths.py` | standard library | under 1 s | the widths at the resonances with \|p\| < q (Section 10.13), and the values of Proposition 10.65 |
| `crosscheck_arb.py` | python-flint | | a ball-arithmetic cross-check of `certify_f0_half.py`; no proof uses it |

While `certify_edge_half.py` runs, it writes the computed values to a file `tau_grid_*.txt` in this folder and prints that file's SHA-256, and its docstring explains how a later run can reuse the file. Without `PROFILE=B`, the script runs with `PROFILE=A`, its default: this uses other parameters, serves only as a consistency check, and takes under nine minutes.

In their comments, the scripts refer to statements by their numbers in the PDF, and some of them also give the LaTeX labels. You can find a label such as `prop:certificate` by searching the `.tex` file for `\label{prop:certificate}`.
