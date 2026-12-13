# Memory from local correction

[Read the manuscript](majority-vote-memory.pdf) · [Go to the proofs](majority-vote-memory.pdf#page=9) · [See what Lean checks](../lean/STATEMENT.md)

Suppose each cell on a line displays two bits. After one period of the drive, the first bit should still be there and the second should have moved one place to the right. Can the system keep doing this when every cell is exposed to noise?

[Pages 1–10](majority-vote-memory.pdf) give the argument. It starts with a distinction that matters for all the models here. A cell can follow its rule perfectly and still copy a neighbour’s mistake. We bound the probability of *violating the rule* at specified places and times, then use the way the rule repairs damage to bound the probability of *reading the wrong answer*.

* **One bit.** On a square with periodic boundaries, the chance of a wrong majority stays exponentially small in the side length through exponentially many steps. [Page 3](majority-vote-memory.pdf#page=3) explains how to count the damage when a fault contributes to many wrong readings.
* **A clock.** Compare two of four registers on a line. After each period the comparison alternates between equal and different. [Page 4](majority-vote-memory.pdf#page=4) shows why this works for two stable trajectories even when no symmetry exchanges them.
* **A message.** With a stronger conditional bound on errors, a single drive can keep one string and move another. A periodic string supplies the ticks of a clock. [Pages 5–7](majority-vote-memory.pdf#page=5) explain why a uniformly random stored message forces every sufficiently small region to share information with its exterior at almost every time in a long experiment. In the spin realization this happens even though each stage destroys entanglement with an external reference.

The chain requires an encoded initial state. Its error bound concerns a specified letter at a specified time. The [assumptions](majority-vote-memory.pdf#page=10) distinguish the two results of Gács used on the line. The [Lean project](../lean/README.md) proves the square-lattice estimates, the register argument given stable trajectories, and finite information and quantum estimates. The construction of the hierarchical automaton and the continuous physical realizations are outside those checks.

## Finding a proof

| Question | Start in the PDF | Source |
| --- | --- | --- |
| How much does voting improve a local reading? | [Theorems 5.1 and 5.6](majority-vote-memory.pdf#page=40) | [Collective readout](chapters/collective-readout.tex) |
| How does the clock work for any integer period? | [Theorem 6.2](majority-vote-memory.pdf#page=57) | [Registers and strings](chapters/reliable-clocks.tex) |
| Can a driven spin chain keep a classical record under coherent errors? | [Theorem 17.6](majority-vote-memory.pdf#page=153) | [Quantum realization](chapters/separable-memory.tex) |
| What must be correlated, even if the sites can be reordered? | [Section 19, results 19.13–19.17](majority-vote-memory.pdf#page=184) | [Storage and transport](chapters/spatial-cost.tex) |
| How does the answer change for a disturbance of unbounded size? | [Part V](majority-vote-memory.pdf#page=205) | [Bursts](chapters/many-site-noise.tex), [gates](chapters/coherent-threshold.tex) and [random updates](chapters/continuous-readout.tex) |
| How long can a weak interaction delay loss of entanglement? | [Theorem 28.1](majority-vote-memory.pdf#page=301) | [Depolarizing qubits](chapters/critical-depolarization.tex) |
| Which oscillator drives work at positive temperature? | [Parts VII–IX](majority-vote-memory.pdf#page=314) | [Autonomous](chapters/autonomous.tex), [smooth periodic](chapters/smooth-drive.tex) and [two-step](chapters/two-step.tex) dynamics |
| What changes in a stationary state? | [Part X](majority-vote-memory.pdf#page=655) | [Stationarity and open questions](chapters/stationarity.tex) |

The [main source](majority-vote-memory.tex) sets the order of the [chapters](chapters/). To build the PDF, run `latexmk -pdf majority-vote-memory.tex` in this directory. The [opening section](chapters/overview.tex) and the [statement guide](../lean/STATEMENT.md) connect the physical results to their mathematical inputs.

## Reproducing the calculations

Some proofs use Python scripts and JSON data files. [Appendix G](majority-vote-memory.pdf#page=689) explains what each program verifies, how to run it and what it prints.

You will need Python 3.10 or later. Most scripts use only the standard library, and the appendix says which ones need numpy and which ones take arguments. Scripts are run from this folder, for example

```sh
python3 -I -B critical_check.py
```

Each program stops where a check fails. On success it normally prints `ALL CHECKS PASSED`, or `ALL ROWS VERIFIED` in the case of `check_sharp.py`. Three programs have special uses. The floating-point spot checks in `check_published.py` are for illustration only, while `refined_hold_kappa_data.py` provides data for `refined_hold_kappa_cert.py`. Run `hold_raise_check.py` with `--raised`, as in the appendix, since the default option needs a file for a different calculation that is unused here. The appendix also identifies sections of the output that are unnecessary for the proofs.

In their comments and output, the scripts refer to statements of the manuscript by their LaTeX labels, such as `tq:lem:catch` or `sl:thm:crit-main`, and searching the [chapter sources](chapters/) for `\label{tq:lem:catch}` takes you to the statement.

Several scripts load other scripts or data files. Before using such a file, the loading script checks its SHA-256 against a value written into the script, and the manuscript's appendix states the same values. As a consequence, any edit to a script, even to a comment, changes its hash, which then has to be updated in every script that loads it and in the appendix.
