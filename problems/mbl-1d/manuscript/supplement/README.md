# Supplementary studies

The [main paper](../mbl.pdf) treats spin motion in the random-field Heisenberg chain and thermal response in finite-range chains. This separate supplement concerns additional spectral questions, other disorder laws and special models. No argument in the main paper depends on the supplement.

[Supplementary PDF](supplement.pdf) · [LaTeX source](supplement.tex) · [Lean statements](../../lean/SUPPLEMENT.md)

The [avalanche argument](../mbl.pdf#page=106) and the [spin memory theorem for a finite bath](../mbl.pdf#page=107) are in the main paper. The supplementary chapters on Quantum Sun give further results about general coupling profiles, eigenvectors and level statistics.

The chapter numbers continue from the main paper. Page numbers start over.

| Topic | Chapters |
| --- | --- |
| A conserved spin, eigenstate labels and the order of limits | [Part IV](../supplement/supplement.pdf#page=5) |
| Constructed disorder laws and level statistics | [Part V](../supplement/supplement.pdf#page=61) |
| Added interactions on long intervals and exceptional field or bond distributions | [Part VI](../supplement/supplement.pdf#page=98) |
| Local changes and dephasing | [Part VII](../supplement/supplement.pdf#page=202) |
| Energy windows and changes of level rank | [Part VIII](../supplement/supplement.pdf#page=259) |
| Exact resonances, spreading in finite volume and examples with unusual disorder tails | [Part IX](../supplement/supplement.pdf#page=324) |
| Spin additions and the Quantum Sun model | [Part X](../supplement/supplement.pdf#page=366) |
| Exchange chains with restrictions on collisions | [Part XI](../supplement/supplement.pdf#page=418) |

## Building the supplement

Build the main paper from its source directory first using `latexmk -pdf mbl.tex`. In this directory run `latexmk -pdf supplement.tex`. The external references use `../mbl.aux`. The paper itself needs no files from this directory.

## Computer calculations

Two rank calculations use arithmetic modulo a prime. Both scripts need only Python 3.

```sh
python3 -I -B jacobi_rank.py
python3 -I -B jacobi_profile_rank.py
```

The first prints the ranks `115 208`. The second prints `239 0 31389`. The definitions and applications are in [Section 41.2](../supplement/supplement.pdf#page=436) and [Section 43.2.3](../supplement/supplement.pdf#page=467).

Two further scripts repeat the arithmetic in [Section 39.8](../supplement/supplement.pdf#page=417). The inequalities are proved independently of these checks. The second script uses NumPy for two illustrations.

```sh
python3 -I -B check_constants_gaps.py
python3 -I -B check_constants_rate.py
```
