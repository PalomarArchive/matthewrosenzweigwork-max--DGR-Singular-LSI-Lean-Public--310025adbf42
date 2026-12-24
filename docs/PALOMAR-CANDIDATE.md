# Standalone Palomar candidate (December 24, 2026)

Source: the complete `LSI/Periodic/Uniform` subtree at
https://github.com/matthewrosenzweigwork-max/DGR-Singular-LSI-Lean-Public/tree/61f22c57f231fe22baafd8a807df45dd05dbe05f/LSI/Periodic/Uniform.

This standalone candidate isolates the newer complete periodic uniform LSI
source, not the October snapshot or the separate whole-space Poincaré library.
The original 381 library source files were initially matched to the
published export SHA-256 ledger. One module now has the precisely recorded
Lean 4.35 compatibility patch in [the port record](LEAN-4.35-PORT.md). All 20 public frozen definition bodies and 11 theorem signatures
are reproduced in `PalomarUniformLSI`. Challenge imports only canonical Mathlib modules; its
11 intentionally unproved theorem declarations have the exact statements.
The independent statement-only module `ULSIStatements` reproduces the
20 definitions and turns the 11 frozen theorem types into closed
proposition definitions. The Challenge contains the identical
canonical-Mathlib-only surface. Solution imports that surface before
the original frozen proofs and applies the existing source declarations.
The single API adjustment does not alter a statement or mathematical argument. There are no admitted proofs in
the candidate Solution.

The original version used Lean 4.34.1 and its pinned Mathlib, and the
published receipts report 381 stock replays, 11 standard-axiom reports,
and a successful primary-theorem two-kernel Comparator run. The current
Palomar minimum is 4.35.0-rc2, so this candidate pins stable Lean v4.35.0
and Mathlib v4.35.0 (56a005855ea17e0b0958f73ec801ae140b0a1679), with
its matching transitive dependency lockfile. The original Lake, dependency
manifest and toolchain are preserved in docs for provenance.
The second official preflight successfully built the whole Lean 4.35.0
proof-bearing library, but its Comparator rejected the raw elaborated
statement for one theorem. See [Comparator-typing repair](COMPARATOR-TYPING.md).
The revised candidate still needs official Comparator/Con-Ron checks; source verification from the older toolchain
must not be confused with verification of this port.

The root Apache-2.0 license applies only to the code in this isolated
candidate, as approved by Matthew Rosenzweig on December 24, 2026.
No manuscript is included or relicensed, and no license is assigned
to the original repository's old trials tree. Mathlib and other fetched
dependencies retain their upstream licenses. The original provenance file
describes the licensing status **before** this candidate was prepared.

## Local preparation checks

Palomar's own metadata, Comparator configuration, and source module/line
validators passed (384 Lean files). The 252-line Challenge (14,941
bytes), after replacing the omnibus Mathlib import by its directly needed
canonical imports, elaborated locally on v4.35.0 with eleven intentional
specification warnings and no errors. A temporary signature-only surrogate
for the original namespace was compiled outside the submission candidate:
all eleven Solution transports elaborated against those exact original
statement signatures. This is a type diagnostic, not a proof-bearing
verification of the original source on the newer Lean toolchain.

Both local statement-only Lean exports were generated successfully. The raw
strict Comparator diagnostic and an equivalent direct environment diagnostic
were stopped after prolonged local processing without a verdict. No
statement mismatch was reported, but no strict-match conclusion follows.
The proof-bearing fresh hosted Palomar verification is required.
