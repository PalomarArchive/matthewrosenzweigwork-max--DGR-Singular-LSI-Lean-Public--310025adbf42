# Uniform Poincaré inequalities for Riesz gases — periodic diffusive extension

Matias Delgadino, Rishabh Gvalani, and Matthew Rosenzweig.

Uniform Poincaré inequalities for smooth tests of N≥2 labeled Riesz particles on the unit torus, with constants independent of N and 0≤β≤B. For d≥2, d−2<s<d and positive kernel coefficient, the canonical and prescribed modulated Gibbs laws admit such estimates uniformly over continuous log backgrounds b with ∫ exp(b)=1 and periodic lift b(x)+κ‖x‖²/2 convex for fixed κ. Under the same background condition, the expanded and literal modulated laws agree for every β≥0. The tagged-particle comparison assumes a measurable nonnegative density q of integral one, a shift c with g+c≥0, and an almost-everywhere bound (g+c)*q≤K. Each marginal is bounded below and above by exp(−BK exp(BK)) and exp(BK) times q-volume, respectively; a many-particle Poincaré constant C transfers to q-volume with constant exp(BK(1+exp(BK))) C. The separate bounded-profile estimates for d≥2 and 0<s<1 assume measurable normalized q with fixed 0<qlo≤q≤qhi almost everywhere. Either the distributional derivative of log q in one oriented coordinate is bounded below by −σ for almost every transverse slice, with one common finite positive measure σ of mass≤S, or the reciprocal of q has a nonnegative nondecreasing modulus w on the periodic lift with ∫₀¹ w(r)r^(−1−s) dr finite. The score-extension estimate in the principal exponent range uses a normalized log background b=b₁+b₂+b₃+c₀: all three periodic lifts are Lipschitz with common bound L, Δb₁≥−κ and D²b₂≤κI distributionally, and b₃=0 or 0≤α≤1, s+1−α<d, with differentiable lift and L-Hölder derivative of exponent α when α>0.

## Exact scope

Exactly the six sealed periodic declarations in the December release, not the Euclidean model or an LSI theorem. Core tests, exact dimension/exponent ranges, background regularity, quantifier order, temperature cap, normalizations and the two law definitions are reproduced verbatim.

- `RieszPoincareDraft.cor_prescribed_torus_DRAFT` — Prescribed-temperature periodic modulated Gibbs law: uniform Poincaré inequality
- `RieszPoincareDraft.pr_tag_torus_DRAFT` — Tagged-particle marginal comparison and transfer of the many-particle inequality to the reference law
- `RieszPoincareDraft.th_pi_DRAFT` — Periodic uniform Poincaré inequality for the canonical Gibbs law under the semiconvex logarithmic background hypothesis
- `RieszPoincareDraft.th_planar_DRAFT` — Two sufficient directional or continuity hypotheses for bounded periodic profiles in the range 0 < s < 1
- `RieszPoincareDraft.thm_scoreextension_DRAFT` — Periodic uniform inequality with a three-term logarithmic background decomposition and distributional or Hölder regularity
- `RieszPoincareDraft.torusModulatedLaw_agree_DRAFT` — Agreement of the expanded and literal periodic modulated laws under Corollary 3.2(1)

The historical `DRAFT` suffix of each theorem is retained because these are the original *sealed* declarations, not unproved drafts. The mathematical definitions (including the interaction, Gibbs laws, and differentiation domain) are reproduced in `Challenge.lean`. Only the named theorem proof holes occur in Challenge; `Solution.lean` imports the original substantive proofs independently of Challenge. The proof source files are the original Apache-2.0 development with module-system wrappers for Palomar and the compiler pin migrated from Lean 4.33.0 to Lean 4.35.0 (Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`).

## Verification

Original release: see [verification](docs/release/VERIFICATION.md), [exact source](https://github.com/matthewrosenzweigwork-max/DGR-Singular-LSI-Lean-Public/tree/61f22c57f231fe22baafd8a807df45dd05dbe05f/Poincare/Diffusive/torus), and [source migration inventory](docs/SOURCE-MIGRATION.json). The original release's successful verification does **not** certify this compiler migration. This candidate must pass a new clean build, axiom audit, and official Comparator preflight. No Palomar registration is claimed.

```sh
lake exe cache get
lake build
lake build Solution Challenge
lake env lean Audit.lean
```

The `Challenge` build emits intentional warnings for the 6 comparison theorem holes only; no such holes are permitted in the proof closure. The exact intake configuration is `comparator-poincare-torus-diffusive.json`; it is a byte-identical copy of the previously verified `comparator.json`, retained for historical receipts. The distinct path identifies this mathematical project separately in the Registry. Run the pinned `Palomar preflight` workflow on the proposed public commit and inspect its full mechanical report before [registry submission](https://submit.palomar-registry.org/). The opposite-domain package is deliberately a distinct Lean project because the model modules share names.

## Licence and provenance

Apache-2.0 for the copied December Poincaré release and packaging only. No licence is assigned here to any excluded trials or manuscript. The predecessor Tablet modules retain their original attribution; see [source attribution](docs/release/SOURCE-ATTRIBUTION.md) and [file origins](docs/TABLET-PROVENANCE.tsv). Third-party dependencies retain their own licences. See [citation](CITATION.bib).

The [Lean 4.35 compatibility follow-up](docs/PREFLIGHT-R1-PORT.md) records the first preflight failure and the API/import adjustments made for the retry. No selected theorem statement was changed; the revised proof-bearing build is not yet certified.
