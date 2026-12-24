# Source-check receipts

This table summarizes the retained receipts for the verified source snapshot. The hashes identify the original records. The summary records prior execution and does not constitute a build or Comparator run of the export.

| Record | Receipt date | SHA-256 |
| --- | --- | --- |
| Source pin covering the 381 library modules, Lake configuration, dependency lock and toolchain declaration | 2026-12-08 | `5b643af79adfc9430791665f037cad140aceceb79f2166d97807a43d090a7643` |
| Independent correspondence review for the root declaration | 2026-12-08 | `73f35a0d2645cf9c32a3e361de5d9c127aca6163df76ec4fcb6ed1f14cdad0bf` |
| Successful fresh build, module replay, and export axiom probes | 2026-12-08 | `ccbae5f5d99b683cd23408fc5c9bdea5fcb86e00c924f15df9a96204128c2ff4` |
| Comparator control run | 2026-12-08 | `8000369bd6ad814230112e3401d5717a193c038d15a0a006ba790ac2b3556561` |
| Successful Comparator run 2 | 2026-12-09 | `c500a7910a1f87b2e8f4f2de032ef3bb3bcc871491214f1d1428233bd5499d9b` |

The fresh build used the named `UniformLSI` target with empty project build artifacts and pinned dependency artifacts. The recorded result is 9,305 successful jobs, no warnings, no missing project modules, 381 successful Lean module replays, and 11 axiom probes using the standard three axioms.

The successful Comparator run used the examined tool builds at revisions `d03acab` (Comparator), `076e8e57` (lean4export), `5ed4a3db` (landrun), and `68d5ca9d` (Nanoda), with Lean v4.34.1. It built and exported the challenge and solution from the unchanged comparison inputs and returned exit status 0 after affirmative messages from both kernels. The controls checked write denial outside the sandbox's allowed paths and write permission inside them, positive acceptance, rejection of a changed theorem type, and rejection of the placeholder axiom. The two negative cases were rejected by Comparator before kernel replay.
