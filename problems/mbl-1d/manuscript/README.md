# The smallest level spacing in the Quantum Sun model

This folder contains the manuscript (`quantum-sun-gaps.pdf`, compiled from `quantum-sun-gaps.tex`) and two Python scripts. The proofs in the manuscript use a number of explicit numerical inequalities, and although each of them is verified by hand in the text, the scripts check them again so that an arithmetic slip would not go unnoticed. What each script checks, its SHA-256 and its expected output are given in the manuscript's appendix "Numerical checks".

Both scripts are run from this folder:

```sh
python3 -I -B check_constants_gaps.py   # standard library only
python3 -I -B check_constants_rate.py   # needs numpy
```

Each of them takes about a second and exits with status 0 when every check passes. In that case, `check_constants_gaps.py` prints `constants ok; stage exponent per unit n' = -16.979506671778296`, and `check_constants_rate.py` prints `constants ok: gamma=0.58496 beta=3.34017 26/beta=7.784 26/ln4=18.755`; after that line, the second script also prints two illustrations that are not used in any proof.

Several proofs rely on results of De Roeck and Hannani, which are collected in the manuscript's section "Inputs". There, each result is cited by its number in the PDF of version 2 of their arXiv preprint, together with line numbers (such as `L1905`) in `MBLQSM.tex`, the TeX source that arXiv distributes with that version.
