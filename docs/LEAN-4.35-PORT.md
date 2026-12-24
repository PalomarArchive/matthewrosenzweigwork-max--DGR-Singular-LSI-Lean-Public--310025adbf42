# Lean 4.35 / Mathlib compatibility record

The first official Palomar preflight of the isolated candidate, commit
`c4ebc4934560d516c3ad2e308433122a3949bf50`, reached Solution build and
reported exactly one compiler error (omitted_error_count = 0):
https://github.com/matthewrosenzweigwork-max/DGR-Singular-LSI-Lean-Public/actions/runs/51626990744.

At line 291 of `UniformLSI/Lib/Mobile/ChartQuadEx.lean`, the Mathlib
v4.35.0 version of `contDiff_apply` expects a type family
`F' : ι → Type`. Its second argument is now explicitly
`(fun _ : Fin d => ℝ)` rather than `ℝ`. The same
`ContDiff.sum` and composition establish the same proof goal.

- Historical source SHA-256: `5c427fe280efe822db1cd4ce6244bcf08f9dc2315e9a2c5c8ec267be649682db`.
- Patched source SHA-256: `80a2b47a87822fc591135af112065e2fe74dc18f83bc83a30b1cb22f2cd96406`.
- Exactly 380 other project source module hashes remain identical.
- The full repository source search found no other occurrences of
  `contDiff_apply`.
- Local Lean v4.35.0 validated the corrected complete
  `ContDiff.sum fun j _ => contDiff_kprof.comp (contDiff_apply ℝ (fun _ : Fin d => ℝ) j)`
  expression in isolation, exit code 0.
- The original historical module ledger remains unchanged. The generation
  script verifies the precise original and corrected digests. None of
  the 20 frozen definitions or 11 theorem signatures changed.

The corrected proof-bearing candidate still requires an official retry
and successful independent kernel verification.
