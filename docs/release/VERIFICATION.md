# Verification

On the original frozen candidate, 936 out of 936 module replays passed, all 14 target statements matched their approved draft statements verbatim, and all 14 target axiom and ABI checks passed. Six torus and eight whole-space target statements passed the native Lake Comparator using Lean 4.33.0 exports and Lake 4.35.0 for comparison. The default kernel was used, not Nanoda. The shared model definitions and pinned dependencies were checked separately from the statement comparison.

The release retains the 14 sealed theorem files. Some identifiers carry the historical DRAFT suffix for compatibility; these declarations have proofs. Unproved working drafts are excluded. The portable source packages separately passed their builds and the axiom probes for all 14 exports. The probes reported only `propext`, `Classical.choice`, and `Quot.sound`. These are separate checks from the historical replay and Comparator above.

The archived Comparator handoff used prebuilt exports from Lean 4.33.0 and lean4export 4.33.0; Lake 4.35.0 performed the native comparison of those exports.
