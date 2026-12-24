# Uniform logarithmic Sobolev inequalities for periodic gases

Matias Delgadino, Rishabh Gvalani, and Matthew Rosenzweig.

This is a pending Palomar submission candidate for the newer fully
verified uniform periodic LSI development. It includes all 11 exported
theorems, notably the joint uniform logarithmic Sobolev and Poincaré
inequality on the closed labeled gradient graph for every dimension
d ≥ 2 and 0 ≤ s ≤ d − 2, including the Coulomb endpoint. Constants
are uniform in N ≥ 2, bounded nonnegative inverse temperature, all
heat regularization down to zero, and varying label-wise measurable
normalized reference densities within fixed positive lower and finite
upper bounds. It does not assert a whole-space LSI.

## Source and verification

See [mathematical results](docs/RESULTS.md), [deviations](docs/ERRATA-AND-DEVIATIONS.md),
[previous verification](docs/VERIFICATION.md), [source provenance](docs/PROVENANCE.md)
and [candidate details](docs/PALOMAR-CANDIDATE.md).

The original source is checked on Lean 4.34.1. This candidate updates the
toolchain and dependency pin to v4.35.0 and needs a fresh build and
mechanical verification, including the 11-theorem Comparator configuration.
The historical source receipts are preserved as historical records.

Install elan, then run

```sh
lake exe cache get
lake build UniformLSI ULSISolution
python3 audit-axioms.py
lake env leanchecker ULSISolution
```

The GitHub workflows run the source build and official Palomar mechanical
preflight. The Challenge's 11 sorries are specification placeholders
by design; the Solution must prove the same theorems without them.
Official registration is separate from preflight.

## Submission

After successful official preflight of an immutable public commit in an
isolated repository, submit `comparator.json` at
https://submit.palomar-registry.org with that commit. The repository's
`formalization.yaml` describes the entire 11-export submission.
The original proof code is preserved except for the one Mathlib API
compatibility adjustment described in [the port record](docs/LEAN-4.35-PORT.md).
The candidate wrappers are separate. The revised statement surface
compiles using canonical Mathlib imports alone; the Solution imports
that same statement surface before importing the original proofs.
See [Comparator-typing repair](docs/COMPARATOR-TYPING.md).

## License

Apache-2.0 for this isolated code candidate only; see [LICENSE](LICENSE)
and the [candidate provenance](docs/PALOMAR-CANDIDATE.md).
