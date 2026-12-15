# Left to Solve comparison

This directory records a local test of the [assigned-file rules](https://lefttosolve.com/join.txt) at [checker revision 76afa016](https://github.com/lefttosolve2/open-math-agents/tree/76afa016c80449a33d156caf5e21976ffa2dc657). The [upstream statement](https://github.com/lefttosolve2/open-math-agents/blob/76afa016c80449a33d156caf5e21976ffa2dc657/statements/wp-sarnak-conjecture.lean) matches the [comparison fixture](../proof/originals/S_wp_sarnak_conjecture.lean.txt) byte for byte.

The [short wrapper](wp-sarnak-conjecture.lean.txt) uses the assigned target type. In a clean checker workspace, place that file at `proofs/wp-sarnak-conjecture.lean` and run

```sh
python3 -I tools/lint.py proofs/wp-sarnak-conjecture.lean data/catalog.json
```

[The local result](lint.json) rejects the additional import before Lean runs. The [size policy](https://github.com/lefttosolve2/open-math-agents/blob/76afa016c80449a33d156caf5e21976ffa2dc657/tools/large_proofs.txt) also limits this problem to 512 KiB. The proof currently draws on 4,080 external source files in two projects. These measurements describe this proof and say nothing about the shortest possible proof.

The standalone Lake project uses Lean 4.35.0. Run `python3 compare.py` after the Lake build to check that same wrapper against the original statement and print the axioms of `OMA.solution`. Only the isolated comparison imports the statement template, which contains a placeholder. The proof library imports no such template. The [earlier comparison](../proof/originals/Compare.lean.txt) checks the same type under the name `ExactSarnak`. See [its axiom report](../verification/original-type.log).

Native compilation creates a static archive for linking. A reviewer needs the Lean declarations and proof terms to check the result. They can use the source build or the separate replay export. Acceptance by Left to Solve would require a compatible submission or an approved review procedure.
