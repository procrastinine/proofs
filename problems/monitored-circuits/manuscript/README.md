# Memory in monitored quantum circuits

[Read the manuscript](monitored-circuits.pdf) · [Opening chapter](chapters/guide.tex) · [Formal proofs in Lean](../lean/README.md)

How long can a circuit keep a qubit entangled with a reference? In the same circuit, an exact test for entanglement can give an exponentially longer lifetime than a test that requires a fixed amount of entropy. Chapter 1 explains how to measure both lifetimes and where to find the proofs.

| Part | Question |
| --- | --- |
| I | When does a path across the circuit decide exact survival, and what changes if we add a band of distant gates? |
| II | How much information can pass through a surviving path as the local dimension varies? |
| III | How does the interaction range affect memory, from a single band to a fixed power law? Chapter 13 describes the last few losses of rank. |
| IV | What can be learned from a stabilizer description, a partial record or a change of operation? |
| V | When does a globally scrambled memory have the same spectral statistics as a Haar circuit? |
| VI | How predictable is survival when we change the measurement schedule? |

Chapter 27 compares the models and identifies the open questions. Part VII collects the assumptions and technical proofs. Appendix J explains the **Lean** and **Lean step** links in the margins and links back to each marked statement.

## Building the PDF

With a recent TeX Live installation, run the following in this directory.

```sh
latexmk -pdf -halt-on-error monitored-circuits.tex
```

[The main file](monitored-circuits.tex) gives the reading order, [layout.tex](layout.tex) defines the page design and [chapters](chapters/) contains the text. Search that directory for a LaTeX label to find a particular result. To update the generated entries in Appendix J, follow the [Lean build guide](../lean/README.md).

## Reproducing the finite checks

Appendix I describes the following independent checks. Only the first script needs NumPy. The others use the Python standard library.

| Script | Calculation |
| --- | --- |
| [gatelaw.py](gatelaw.py) | Enumerates the symplectic group on four binary coordinates to check the single-gate law. |
| [clifford_checks.py](clifford_checks.py) | Enumerates the two-qubit Clifford group and checks the gate law and counts product gates, entangled states in the orbit of the two-qubit zero state and gates that read out a given Pauli observable. |
| [clifford_weak_margins.py](clifford_weak_margins.py) | Verifies the inequalities used at weak monitoring. |
| [toric_margins.py](toric_margins.py) | Checks the rational bounds for the toric comparison. |

For example, with [uv](https://docs.astral.sh/uv/) installed, run

```sh
uv run --no-project --with numpy python -I -B gatelaw.py
uv run --no-project python -I -B clifford_checks.py
uv run --no-project python -I -B clifford_weak_margins.py
uv run --no-project python -I -B toric_margins.py
```
