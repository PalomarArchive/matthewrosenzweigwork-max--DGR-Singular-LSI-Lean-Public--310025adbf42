# Verification

The package contains the 381 Lean modules of the checked `UniformLSI` library target. The toolchain is Lean v4.34.1 (commit `5045d0056413266e57c625dcd7c365b10e377c52`), with Mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612` and the transitive revisions in [the lockfile](../lake-manifest.json).

## Checks recorded for the source snapshot

| Check | Result and scope |
| --- | --- |
| Fresh project build | The named `UniformLSI` target completed 9,305 jobs with zero warning lines. |
| Lean module replay | `leanchecker` passed for 381 of 381 project modules, with none missing. |
| Axiom probe | All 11 theorem exports reported only `propext`, `Classical.choice`, and `Quot.sound`. |
| Statement and source correspondence | An independent model review matched the root declaration and its 18-definition closure to the mathematical source. The reviewer also re-elaborated the root and an independently written type probe. This establishes the scope of the comparison. |
| [Comparator](https://github.com/leanprover/comparator) | The completed run accepted the challenge/solution pair for `UniformLSI.uniform_labeled_inequalities` with both the Lean default kernel and the independent Nanoda kernel. The challenge and solution built and exported successfully. |
| Comparator controls | The filesystem write-denial check behaved as expected, both kernels accepted the positive control, and Comparator rejected the changed-type and inadmissible-axiom controls. |

The build, replay, and axiom checks cover the named library and its 11 exports. Comparator covers the single root theorem and its solution proof. An earlier default-build attempt failed on the scratch target. The first Comparator attempt stopped during the solution build after an out-of-memory kill and yielded no verdict. See the [receipt summary](SOURCE-CHECKS.md) for the dated records and digests.

## Export checks

The [module ledger](MODULE-PROVENANCE.tsv) compares all 381 source files to their counterparts from that snapshot. Changes in source files are confined to comments, with code layout, module paths, imports, proof text, 11 theorem signatures, and 20 statement-facing definitions preserved. The [declaration ledger](DECLARATION-PRESERVATION.tsv) identifies the declarations individually. The Lake configuration removes the scratch library and sets the unchanged `UniformLSI` library as the default target. The toolchain and dependency revisions are identical to those in the checked input.

The source comparison passed. On December 9, 2026, a fresh build of this export completed all 9,305 jobs with no warnings. The 11-export axiom audit reported only `propext`, `Classical.choice`, and `Quot.sound`, and `leanchecker` replay passed all 381 modules. The source snapshot's separate Comparator verdict is recorded above.

## Reproduce the build and axiom audit

In a fresh checkout with [elan](https://github.com/leanprover/elan) and Python 3, run from the package directory:

```sh
lake exe cache get
lake build
./audit-axioms.py
```

`Audit.lean` imports the 11 theorem-bearing modules and prints their transitive axiom dependencies. The executable validates the names, count, and permitted axioms and exits with an error on a Lean failure or unexpected output. To replay one module after building, run `lake env leanchecker UniformLSI.Frozen.UniformLabeledInequalities`. For the full 381-module replay, use the file paths from the module ledger as module names by dropping `.lean` and replacing each slash with a period.
