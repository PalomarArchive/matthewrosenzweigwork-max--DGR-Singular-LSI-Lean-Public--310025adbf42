# Uniform logarithmic Sobolev inequalities for periodic gases

The Lean theorem `UniformLSI.uniform_labeled_inequalities` proves logarithmic Sobolev and Poincaré inequalities for labeled Gibbs laws on the unit flat torus. The constants are uniform in the particle number, inverse temperature in any fixed bounded interval, heat regularization down to zero, and measurable one-particle reference densities with fixed positive lower and finite upper bounds. The range includes the Coulomb endpoint `s = d − 2` in every dimension `d ≥ 2`.

The [results page](docs/RESULTS.md) gives the parameter ranges, closed gradient domain, and links to all 11 theorem exports. The [main Lean declaration](UniformLSI/Frozen/UniformLabeledInequalities.lean) includes both inequalities.

## Build and check

Install [elan](https://github.com/leanprover/elan) and Python 3. From this directory, in a fresh checkout, run:

```sh
lake exe cache get
lake build
./audit-axioms.py
```

The package pins Lean v4.34.1 and Mathlib revision `d13f23b723b8a846827a245b89c10fc7d3f11612`. The [dependency manifest](lake-manifest.json) fixes the transitive revisions. The audit checks the 11 exported theorems for dependencies on axioms other than `propext`, `Classical.choice`, and `Quot.sound`.

See [verification](docs/VERIFICATION.md) for the checked source snapshot, the scope of Comparator, and Lean module replay. See [provenance and licensing](docs/PROVENANCE.md) for the source ledger, dependency credit, and citation guidance.

## Errata and deviations

There are zero substantiated external-literature errata. The [record of errata and deviations](docs/ERRATA-AND-DEVIATIONS.md) lists eleven choices in formalizing the mathematical source, including the treatment of the kernel at a collision, extended entropy, and the closed gradient domain.
