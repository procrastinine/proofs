# Weak thermal quenches at one-dimensional quantum critical points

This folder contains the manuscript (`potts-quench.pdf`, compiled from `potts-quench.tex`) and a Python script that one of its proofs relies on. Not every result in the manuscript is proved unconditionally, so its introduction marks each one as proved, as proved given cited theorems, or as depending on one of three hypotheses; these hypotheses are stated in its section "Hypotheses".

Two of the proofs use a computer, and in both cases the arithmetic is exact. For the proof of Proposition `prop:four-site`, a four-site sign certificate is computed by `independent_four.py`, which needs only Python 3.9 or later and its standard library. You can run it from this folder:

```sh
python3 -I -B independent_four.py
```

It takes less than a second, and if any of its checks fails, it stops with an error. In the proof of Lemma `lem:annni-W`, on the other hand, the program is printed in the manuscript itself, right after the proof.

Here, statements are named by their LaTeX labels. To find one, search `potts-quench.tex` for its label, for example `\label{prop:four-site}`.
