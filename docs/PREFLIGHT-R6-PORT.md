# Lean 4.35 compatibility follow-up, round 6

[Official preflight run 51644521012](https://github.com/matthewrosenzweigwork-max/DGR-Singular-LSI-Lean-Public/actions/runs/51644521012) failed at Solution compilation. The sixth run failed at the documentation-comment placement introduced in round 5, before elaborating the theorem. Lean requires its scoped set_option commands before the attached declaration docstring. The options were moved to precede the same unchanged comment; theorem and proof, exact scope and finite heartbeat budgets are unchanged. The revised command/docstring structure is tested in the Lean 4.35 R6 syntax-and-completeness snippet. The analogous Family theorem already had the correct command placement.

No theorem statement, physical definition, or selected target is changed. Source hashes are recorded in `SOURCE-MIGRATION.json`; fresh official proof-bearing verification remains required.

Changed Lean files:
- `RieszPoincare/Providers/TorusPair/RegBounds.lean`
