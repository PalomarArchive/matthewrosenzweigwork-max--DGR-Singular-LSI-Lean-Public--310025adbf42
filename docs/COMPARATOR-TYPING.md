# Comparator statement-surface repair

The second official Palomar preflight, run 51630394505 at commit
`a664ed2a16f078ad0847fe21bfd286aa079d5309`,
completed its full proof-bearing Lean 4.35.0 Solution build (9,427 jobs).
Comparator subsequently reported that the raw theorem statement of
`PalomarUniformLSI.heatKernel_fourierCoeff` did not match the Challenge.

The old wrapper copied the text of the frozen signatures and definitions
into two compilation contexts: Challenge with the restricted canonical
Mathlib imports, and Solution with those imports plus the original
proof modules. Definitional equality was enough for Lean elaboration,
but Comparator requires raw equality of the exported expression closure.
Additional imports can alter elaboration choices even for equal terms.

The revised candidate isolates the canonical-import-only statement
surface in `ULSIStatements.lean`. Challenge contains this identical
surface. The 20 original definitions remain unchanged, and each of
the 11 complete theorem types is placed, binder for binder, in a named
proposition definition. Challenge selects all 11 theorem names, now
typed at these definitions; Solution imports `ULSIStatements` and
applies the exact original proofs. No arbitrary theorem assumptions,
new axioms, or admitted proofs are introduced into the Solution.

The unchanged 11 theorem target names and coverage, original frozen
declarations, original dependency proofs, and single documented
Lean 4.35 API port are preserved. All 20 definition bodies and 11
proposition definitions are generated from the released source, and both
statement modules use identical canonical imports. The generator has
no dependence on the original theorem proof bodies except to locate the
end of their signatures.

The revised Challenge and statement-only module elaborate locally on
Lean 4.35.0 with autoImplicit=false, and all 11 proof transports also
elaborate in a signature-only diagnostic outside this candidate.
The official proof-bearing verification of the revised candidate is
pending; none of these local checks substitutes for it.
