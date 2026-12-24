# Lean 4.35 compatibility follow-up, round 4

[Official preflight run 51638129833](https://github.com/matthewrosenzweigwork-max/DGR-Singular-LSI-Lean-Public/actions/runs/51638129833) failed at Solution compilation. The two failing modules use the old EuclideanSpace.norm_single name, now PiLp.norm_single. Corrected the same exact lemma in the five source modules where the obsolete name remained (including three downstream modules). The replacement unit-coordinate norm lemma was verified in Lean 4.35.0 in round 3; the theorem statements and computations are unchanged.

No theorem statement, physical definition, or selected target is changed. Source hashes are recorded in `SOURCE-MIGRATION.json`; fresh official proof-bearing verification remains required.

Changed Lean files:
- `RieszPoincare/Providers/PlanarCount/KernelBounds.lean`
- `RieszPoincare/Providers/SmoothCase/MPCloseCut/Quad.lean`
- `RieszPoincare/Providers/SmoothCase/MidFreq/Field.lean`
- `RieszPoincare/Providers/SmoothCase/MidFreq/Potential.lean`
- `RieszPoincare/Providers/TorusPair/TContraction.lean`
