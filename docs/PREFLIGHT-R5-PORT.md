# Lean 4.35 compatibility follow-up, round 5

[Official preflight run 51641216697](https://github.com/matthewrosenzweigwork-max/DGR-Singular-LSI-Lean-Public/actions/runs/51641216697) failed at Solution compilation. The remaining failure was deterministic typeclass heartbeat exhaustion while synthesizing the standard CompleteSpace instance for continuous linear maps between finite-dimensional Euclidean spaces during summability of covTerm. Use finite local heartbeat budgets of 1,000,000 total and 200,000 typeclass, without changing any proof, mathematical hypothesis or kernel setting. The exactly analogous covariance-series statement in MPCloseCut/Family is proactively given the same local budgets.

No theorem statement, physical definition, or selected target is changed. Source hashes are recorded in `SOURCE-MIGRATION.json`; fresh official proof-bearing verification remains required.

Changed Lean files:
- `RieszPoincare/Providers/SmoothCase/MPCloseCut/Family.lean`
- `RieszPoincare/Providers/TorusPair/RegBounds.lean`
