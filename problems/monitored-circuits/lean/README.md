# Formal proofs for Memory in monitored quantum circuits

[Manuscript](../manuscript/monitored-circuits.pdf) · [Mathematical statements](STATEMENT.md) · [Correspondence index](formalization.yaml) · [Verification output](VERIFICATION.txt)

A proof about a finite circuit and a proof about the scaling of random lattices often use different tools. To see where the two meet, start with Proposition `prop:bond:linear` in the [cylinder appendix](../manuscript/chapters/cylinder.tex). Given two bounds for independent bonds, Lean proves that the mean exact lifetime of an encoded qubit grows linearly with the size of the ring, even with both counts fixed in each layer. The proof of the two bounds on the lattice is in the manuscript.

## Finding a theorem

The PDF links a green **Lean** mark to a full correspondence and a brown **Lean step** mark to an ingredient or restricted statement. Appendix J explains what is proved and where the paper argument continues. To look up the source, search for the LaTeX label in [formalization.yaml](formalization.yaml). An entry includes its chapter, line, status, theorem names and Lean files. An unmarked statement has no claimed formal proof.

The [statement guide](STATEMENT.md) gives the conventions behind the formal statements. A useful first example is [Reference.lean](Monitored/Reference.lean), which gives the reference rank for all consistent records of one wiring. [CriticalTime.lean](Monitored/CriticalTime.lean) follows that rank through the random circuit. For a result about entropy, see [Filters.lean](Monitored/Filters.lean).

## Building and checking

With Lean installed through elan and Ruby available, run from this directory

```sh
./verify.sh
```

The toolchain is pinned in [lean-toolchain](lean-toolchain), and [lakefile.toml](lakefile.toml) and [lake-manifest.json](lake-manifest.json) specify Mathlib and its dependencies. The first build needs those dependencies available locally or network access. To work on one proof you can use `lake build Monitored.Reference`.

[Monitored.lean](Monitored.lean) imports the development. [Audit.lean](Audit.lean) checks that every module below `Monitored/` was loaded, collects the transitive axioms of every project declaration and rejects any outside `propext`, `Classical.choice` and `Quot.sound`. It writes an index of theorem names and their defining modules under `.lake/build/`. The final comparison checks each link against that index and every numbered statement against its source. It cannot decide whether a mathematical statement and its interpretation in prose agree. The scope notes make that comparison possible for the reader.

## Updating the correspondence

Edit [formalization.yaml](formalization.yaml) first. Keep entries in reading order, with a separate entry for each numbered theorem, lemma, corollary, proposition, external result, definition, remark and example. Use `proved` for a full correspondence, `partial` for an ingredient or restriction and `not-formalized` when no link is claimed. A partial entry should identify the omitted argument.

Run `ruby manuscript_table.rb` to update the margin links and [appendix entries](../manuscript/chapters/lean-entries.tex). The command `ruby manuscript_table.rb --check` reports differences without writing. After a change, run `./verify.sh` and rebuild the [PDF](../manuscript/README.md).
