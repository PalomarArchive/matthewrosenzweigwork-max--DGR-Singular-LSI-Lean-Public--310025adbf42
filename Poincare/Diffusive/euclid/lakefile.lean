import Lake
open Lake DSL

package «rieszPoincare_euclid» where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "db584cd6d46c92f209a44c0f1c829460d327499d"

/-- Imported Tablet library; see docs/TABLET-PROVENANCE.tsv. -/
lean_lib «Tablet» where
  srcDir := "."
  globs := #[.submodules `Tablet]

/-- Frozen, sorry-free definitions (FROZEN_DEFINITION). -/
lean_lib «RieszPoincareDefs» where
  srcDir := "."
  globs := #[.submodules `RieszPoincare.Defs]

/-- Provider modules: ordinary proofs below the frozen anchors, audited before sealing.
They must never import a DRAFT (FROZEN_UNPROVED) statement module. -/
lean_lib «RieszPoincareProviders» where
  srcDir := "."
  globs := #[.submodules `RieszPoincare.Providers]

@[default_target]
lean_lib PoincareResults

lean_lib RieszPoincareStatements where
  srcDir := "."
  globs := #[.submodules `RieszPoincare.Statements]
