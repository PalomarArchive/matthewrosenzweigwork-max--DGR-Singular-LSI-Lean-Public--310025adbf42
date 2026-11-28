# Uniform Poincaré inequalities for Riesz gases

Matias Delgadino, Rishabh Gvalani, and Matthew Rosenzweig.

This Lean development contains the periodic and whole-space results of the Riesz–Poincaré extension, including comparisons of the Gibbs-law definitions and the prescribed-temperature corollaries. The hypotheses and parameter ranges are those of the 14 exported declarations: [torus](torus/docs/RESULTS.md) and [whole space](euclid/docs/RESULTS.md).

The torus and whole-space packages have distinct models and are built separately. Install [elan](https://github.com/leanprover/elan), enter either directory, and run:

    lake exe cache get
    lake build
    lake env lean Audit.lean

Both packages pin Lean v4.33.0 and Mathlib revision db584cd6d46c92f209a44c0f1c829460d327499d. The Tablet modules carry forward definitions and proofs from the DGR singular-LSI development. The release sources are licensed under [Apache 2.0](LICENSE); third-party dependencies retain their own licenses.

See [verification](docs/VERIFICATION.md) and [errata and deviations](docs/ERRATA-AND-DEVIATIONS.md).

See [source attribution](docs/SOURCE-ATTRIBUTION.md) for the copied Tablet modules and their exact predecessor revision.

See [citation](CITATION.bib) for this extension.
