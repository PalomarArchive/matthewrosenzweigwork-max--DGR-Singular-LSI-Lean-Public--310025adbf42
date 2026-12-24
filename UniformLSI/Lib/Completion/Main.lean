module

public import Mathlib
public import UniformLSI.Lib.Completion.Factor

/-!
# `prop:common-completion` (entry point)

Aggregates the completion chain: `coreLaw`, `CoreDefectiveLSI` (`Defs`), `large_heat`
(`LargeHeat`), `completion_lsi` (`Lsi`) and `common_completion` (`Factor`).
Namespace `UniformLSI.Lib.Completion`.
-/

@[expose] public section
