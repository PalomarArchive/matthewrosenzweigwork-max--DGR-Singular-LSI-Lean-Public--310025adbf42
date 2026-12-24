# Lean 4.35 compatibility follow-up, round 3

[Official preflight run 51634507358](https://github.com/matthewrosenzweigwork-max/DGR-Singular-LSI-Lean-Public/actions/runs/51634507358) failed at Solution compilation. The only reported failed module lacked the theorem hasDerivAt_of_hasDerivAt_of_ne. The exact Lean 4.35 Mathlib declaration lives in Mathlib.Analysis.Calculus.FDeriv.Extend. Explicit import restores the same proof with no mathematical change.

No theorem statement, physical definition, or selected target is changed. Source hashes are recorded in `SOURCE-MIGRATION.json`; fresh official proof-bearing verification remains required.

Changed Lean files:
- `RieszPoincare/Providers/TorusIBP/Flat.lean`
