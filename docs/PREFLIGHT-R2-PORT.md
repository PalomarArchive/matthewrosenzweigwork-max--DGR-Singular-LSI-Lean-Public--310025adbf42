# Lean 4.35 compatibility follow-up, round 2

[Official preflight run 51630813012](https://github.com/matthewrosenzweigwork-max/DGR-Singular-LSI-Lean-Public/actions/runs/51630813012) failed at Solution compilation. The remaining first-layer failures were updated Finset nonnegative product inequalities, exact renamed iterated derivative of zero, one smoothness module heartbeat budget, explicit measurable-map side condition for Measure.map_smul, and coordinatewise measurability of the same lineVec map instead of requiring an unavailable BorelSpace instance. Matching old nonnegative-product APIs were corrected wherever the source supplied both hypotheses. The coordinatewise measurability and renamed product and derivative lemmas passed actual Lean 4.35 reproduction.

No theorem statement, physical definition, or selected target is changed. Source hashes are recorded in `SOURCE-MIGRATION.json`; fresh official proof-bearing verification remains required.

Changed Lean files:
- `RieszPoincare/Providers/PeriodicBulk/Assembly/FixedN.lean`
- `RieszPoincare/Providers/PeriodicBulk/Assembly/KernelBridge.lean`
- `RieszPoincare/Providers/PeriodicBulk/Assembly3/BlockMult.lean`
- `RieszPoincare/Providers/PeriodicBulk/Assembly5/SlotCell.lean`
- `RieszPoincare/Providers/PeriodicBulk/Assembly6/Bridge.lean`
- `RieszPoincare/Providers/PlanarCount/Common.lean`
- `RieszPoincare/Providers/PlanarCount/DirAux.lean`
- `RieszPoincare/Providers/PlanarMain/Smoothing/Limit.lean`
- `RieszPoincare/Providers/SmoothCase/Micro/DiluteFlow.lean`
- `RieszPoincare/Providers/SmoothCase/MidEqV/Bounds.lean`
- `RieszPoincare/Providers/SmoothCase/MidFreq/Damping.lean`
- `RieszPoincare/Providers/SmoothCase/MidTestCost/Bump.lean`
- `RieszPoincare/Providers/SmoothCase/Middle/Cells.lean`
- `RieszPoincare/Providers/SmoothCase/MiddleCore/Assembly.lean`
- `RieszPoincare/Providers/TorusCrs/FarImages.lean`
- `RieszPoincare/Providers/TorusPair/RegBounds.lean`
- `RieszPoincare/Providers/TorusPair/RegTorusDist.lean`
