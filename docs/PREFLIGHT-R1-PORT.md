# Lean 4.35 compatibility follow-up

Official preflight [run 51627150536](https://github.com/matthewrosenzweigwork-max/DGR-Singular-LSI-Lean-Public/actions/runs/51627150536) stopped in Solution compilation before Comparator. The reported failures are port API/import changes rather than a change to the original mathematical target. This repair changes no theorem statement, physical law, hypotheses, proof dependency goal or selected Comparator declaration.

Measurability API (`Measurable.of_eval`), `PiLp.single_apply`, finite-Lp predicate and quasi-measure-preserving namespace, the current map-probability instance, dependent family argument of `contDiff_apply`, and a bounded heartbeat increase for the previously timing-out smoothness lemma.

The exact preflight input remains recorded in source history; `SOURCE-MIGRATION.json` records old and revised hashes. A fresh full proof-bearing preflight is required.

Changed Lean sources:
- `RieszPoincare/Providers/BulkCube/Kernel.lean`
- `RieszPoincare/Providers/Chamber/Poincare.lean`
- `RieszPoincare/Providers/PeriodicBulk/Assembly/KernelBridge.lean`
- `RieszPoincare/Providers/PeriodicBulk/Assembly/Transport.lean`
- `RieszPoincare/Providers/PeriodicBulk/Assembly3/BlockDisint.lean`
- `RieszPoincare/Providers/PeriodicBulk/Assembly3/BlockLift.lean`
- `RieszPoincare/Providers/PeriodicBulk/Assembly3/BlockMult.lean`
- `RieszPoincare/Providers/PeriodicBulk/Disintegration.lean`
- `RieszPoincare/Providers/PeriodicBulk/Pullback.lean`
- `RieszPoincare/Providers/PeriodicBulk/TorusCells.lean`
- `RieszPoincare/Providers/PlanarCount/Common.lean`
- `RieszPoincare/Providers/PlanarCount/DirMain.lean`
- `RieszPoincare/Providers/PlanarCount/DirVelocity.lean`
- `RieszPoincare/Providers/PlanarCount/LineDeriv.lean`
- `RieszPoincare/Providers/PlanarMain/Bins.lean`
- `RieszPoincare/Providers/PlanarMain/Smoothing/Line.lean`
- `RieszPoincare/Providers/PlanarModulus/Kernel.lean`
- `RieszPoincare/Providers/PlanarModulus/Velocity.lean`
- `RieszPoincare/Providers/SmoothCase/MBWeak/Separation.lean`
- `RieszPoincare/Providers/SmoothCase/MBZeroDens/WeakGrad.lean`
- `RieszPoincare/Providers/SmoothCase/Macro/Law.lean`
- `RieszPoincare/Providers/SmoothCase/Micro/DiluteFlow.lean`
- `RieszPoincare/Providers/TorusIBP/Periodic.lean`
- `RieszPoincare/Providers/TorusKernel/TaggedParticle.lean`
- `RieszPoincare/Providers/TorusKernel/TorusTools.lean`
- `RieszPoincare/Providers/TorusPair/CommonDeformation.lean`
- `RieszPoincare/Providers/TorusPair/RegBounds.lean`
- `RieszPoincare/Providers/TorusPair/RegTorusDist.lean`
- `Tablet/RieszZeroCutoffSmooth.lean`
- `Tablet/ProbabilityMapCompat.lean`
