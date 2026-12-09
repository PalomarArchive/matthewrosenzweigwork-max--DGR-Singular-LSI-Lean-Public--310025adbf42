# Errata and deviations

An erratum requires an established error in a source assertion. A choice of convention, a restriction of an intermediate result, or an alternative proof of the intended statement is recorded as a deviation. The mathematical source is “Uniform logarithmic Sobolev inequalities for periodic gases with measurable reference densities,” in the fixed version used for the correspondence review. Locations below identify its results by subject. Counts refer to numbered entries, including grouped proof choices.

| Source | Errata | Deviations |
| --- | ---: | ---: |
| Uniform logarithmic Sobolev inequalities for periodic gases with measurable reference densities | 0 | 11 |
| External literature | 0 substantiated | 0 asserted |
| Total | 0 | 11 |

## Mathematical source

### Errata

None. The source checks for the main declaration `UniformLSI.uniform_labeled_inequalities` reported only `propext`, `Classical.choice`, and `Quot.sound`. [Verification](VERIFICATION.md).

### Deviations

1. **Periodic kernel at a collision.** At zero heat and zero displacement, the real-valued kernel assigns zero where the singular kernel is described by the value $+\infty$. The companion theorem proves that changing this point value leaves the normalized Gibbs law invariant. [`kernel`](../UniformLSI/Frozen/Kernel.lean), [`gibbsLaw_collision_value`](../UniformLSI/Frozen/GibbsLawCollisionValue.lean).
2. **Fourier characterization of the kernel.** Lean defines the kernel by the heat integral. Integrability, the Fourier coefficients, and almost-everywhere uniqueness among integrable functions are conclusions of the characterization theorem. [`kernel_characterization`](../UniformLSI/Frozen/KernelCharacterization.lean).
3. **Reference densities in the uniform labeled inequalities.** The theorem retains measurability, gives the two-sided bounds almost everywhere, and states the Haar normalization of each density as an integral equality. [`uniform_labeled_inequalities`](../UniformLSI/Frozen/UniformLabeledInequalities.lean).
4. **Entropy of a nonnegative function.** The entropy takes values in $[0,\infty]$ and is $+\infty$ exactly when the logarithmic term is not integrable. In the integrable case the real formula is nonnegative and its coercion to extended nonnegative reals preserves its value. [`entropyExt`](../UniformLSI/Frozen/EntropyExt.lean), [`entropyExt_formula_nonneg`](../UniformLSI/Frozen/EntropyExtFormulaNonneg.lean).
5. **Ground-state transform and upper-Laplacian Poincaré estimate.** The versions used for these steps concern products of flat tori. The labeled inequalities retain their torus scope. [`torus_entropy_conjugation`](../UniformLSI/Lib/GroundState/Conjugation.lean), [`torus_upper_laplacian_pi`](../UniformLSI/Lib/UpperLap/Main.lean).
6. **Domain of the uniform labeled inequalities.** The closure in graph norm is represented by a closed graph in the product of the scalar and vector-valued $L^2$ spaces. Closability and the collision-free smooth core are stated and proved separately. [`gradientGraphClosure`](../UniformLSI/Frozen/GradientGraphClosure.lean), [`gradientForm_closable_and_core`](../UniformLSI/Frozen/GradientFormClosableAndCore.lean).
7. **Collision-free core and tightening.** The collision cutoffs use a smooth periodic distance surrogate, with a dyadic smoothing of the logarithmic cutoff in dimension two. The Rothaus proof uses an entropy dual bound and truncation followed by lower semicontinuity. The upper-Laplacian estimate uses smooth cutoffs and a smooth exponential test. These choices supply proofs of intermediate steps without changing the headline statements. [Core approximation](../UniformLSI/Lib/Core/CoreEquality.lean), [Rothaus inequality](../UniformLSI/Lib/GroundState/Rothaus.lean), [upper-Laplacian estimate](../UniformLSI/Lib/UpperLap/Main.lean).
8. **Regular conditional estimate.** The source criterion used in the proof works at positive heat on finite point charges, with constants permitted to depend on the fixed kernel and multiplier bounds. The source estimates used for the conditional law work in the smooth regimes needed by their applications. The Hardy bound is proved for the inverse-square weight. The zero-heat passage and the closed-graph extension occur at the level of the final Gibbs law. [`source_lsi`](../UniformLSI/Lib/Regular/Source.lean), [`hardy`](../UniformLSI/Lib/Regular/Weight.lean), [`coulomb_bounded_source`](../UniformLSI/Lib/Seeds/Bounded.lean), [`zero_heat_closure_gibbsLaw`](../UniformLSI/Lib/ZeroHeat/Main.lean).
9. **Positive Coulomb core, replacement, and selections.** The short-range profile, replacement, sparse-jump estimates, and probabilistic selections are established for the positive-heat core used in the proof. The sparse estimates encode allowable deletions by a bound on the number of omitted neighbors, and the pair estimate uses smooth tests along the two-label fibers. The cutoff and doubling properties are explicit inputs to the selection estimates. [`hs_doubling`](../UniformLSI/Lib/Seeds/Profile.lean), [`conditional_replacement`](../UniformLSI/Lib/Replace/Main.lean), [sparse-jump estimates](../UniformLSI/Lib/Sparse/Main.lean), [`sel_seeds`](../UniformLSI/Lib/SelSeeds/Main.lean).
10. **Coulomb pair curvature and internal form.** The local pair construction uses charts of controlled radius and the direct radial-flux identity. The Euclidean distributional Laplacian identity is outside the scope of this radial helper. The curvature estimate uses a reference-density-weighted matrix with the required weak divergence identity at positive heat. The internal form used for the entropy estimate is proved for smooth tests. The capped and row forms from the source are outside this intermediate result. [`newton_radial_flux`](../UniformLSI/Lib/Mobile/Newton.lean), [`mobile_coulomb_curvature`](../UniformLSI/Lib/MobCurv/MobE4.lean), [`mobile_internal_form`](../UniformLSI/Lib/Forms/Main.lean).
11. **Large-row estimate and Coulomb completion.** The large-row estimate takes a smooth internal-form bound and permits the threshold parameters to satisfy inequalities. The final proof supplies that bound and chooses the core scale before taking the uniform estimates. The zero-heat and closed-graph conclusion comes from completion at the full law. [`unified_high_row_of_internal`](../UniformLSI/Lib/HighRow/Main.lean), [`coulomb_core_lsi`](../UniformLSI/Lib/CoulombCore/Main.lean), [`completion_lsi`](../UniformLSI/Lib/Completion/Lsi.lean).

## External literature

### Errata

None substantiated. This record makes no correction to a published mathematical result.

### Deviations

None asserted. The entries above concern the mathematical source of this formalization. See the [results page](RESULTS.md) for the precise scope of the theorem exports.
