# Majority-vote memory at positive temperature

This folder contains the manuscript (`majority-vote-memory.pdf`, compiled from `majority-vote-memory.tex`) together with the computer-assisted checks that its proofs use, which consist of Python scripts and the `.json` data files that some of them read. All of the scripts are described in the manuscript's appendix "Computer-assisted checks and supplementary scripts", which says for each one what it verifies, how to run it and what it prints.

You will need Python 3.10 or later. Most scripts use only the standard library, and the appendix says which ones need numpy and which ones take arguments. Scripts are run from this folder, for example

```sh
python3 -I -B critical_check.py
```

If one of its checks fails, a script stops with an error at that point; otherwise its last line is `ALL CHECKS PASSED`, or `ALL ROWS VERIFIED` in the case of `check_sharp.py`. Three scripts behave differently. `check_published.py` prints floating-point spot checks and is not used by any proof, `refined_hold_kappa_data.py` contains only data for `refined_hold_kappa_cert.py` and prints nothing, and `hold_raise_check.py` has to be run with `--raised`, as the appendix shows: without that option, it looks for `hr_cert.json`, the data file of a variant that no proof uses, which is not included here. Some scripts also print sections that no proof uses, and the appendix marks each of them.

In their comments and output, the scripts refer to statements of the manuscript by their LaTeX labels, such as `tq:lem:catch` or `sl:thm:crit-main`, and searching `majority-vote-memory.tex` for `\label{tq:lem:catch}` takes you to the statement.

Several scripts load other scripts or data files. Before using such a file, the loading script checks its SHA-256 against a value written into the script, and the manuscript's appendix states the same values. As a consequence, any edit to a script, even to a comment, changes its hash, which then has to be updated in every script that loads it and in the appendix.

Toom's theorem, in the forms that the manuscript cites, also has a Lean proof, which you can find in [`problems/gacs-1d/lean`](../../gacs-1d/lean).
