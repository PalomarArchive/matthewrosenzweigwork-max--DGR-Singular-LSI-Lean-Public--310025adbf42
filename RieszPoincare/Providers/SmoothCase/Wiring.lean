module

public import RieszPoincare.Providers.SmoothCase.Top
public import RieszPoincare.Providers.PeriodicBulk.Assembly6.Main

@[expose] public section

set_option autoImplicit false

/-!
# Wiring `prop:periodic-bulk` into the smooth case


so `thm:scoreextension#smooth-case` rests only on `MacroLevelsStmt`, `MiddleStmt`, `MicrosumStmt`.

-/

namespace RieszPoincare.Providers.SmoothCase

open RieszPoincare.Providers.PeriodicBulk

/-- `periodic_bulk` gives the centered interface. -/
theorem periodicBulkCentered_of_stmt (hP : PeriodicBulk.Assembly6.PeriodicBulkStmt) :
    PeriodicBulkCentered := by
  intro d hd s u a B ql qh hs0 hs hsu hud ha hql _hlq
  obtain ⟨⟨K₀, M₀, hKM⟩, -⟩ := hP d hd s u a B ql qh hs (hsu.trans hud) hsu hud ha hql
  refine ⟨K₀, M₀, fun K hK M hM => ?_⟩
  obtain ⟨hocc, C, hC, hcent⟩ := hKM K hK M hM
  have hW : ∀ N : ℕ, 2 ≤ N → (N : ℝ) ^ (-(1 / s)) ≤ ((2 : ℝ) ^ hLevel s N)⁻¹ ∧
      ((2 : ℝ) ^ hLevel s N)⁻¹ < 2 * (N : ℝ) ^ (-(1 / s)) := fun N hN => by
    have := hLevel_spec hs0 (N := N) (by omega)
    rwa [neg_div] at this
  refine ⟨fun ε hε => ?_, C, hC, fun N hN β hβ hβB q hqm hq1 hqb f hf =>
    hcent N (hLevel s N) (hW N hN).1 (hW N hN).2 β hβ hβB q hqm hqb hq1 f hf⟩
  obtain ⟨N₀, hN₀⟩ := hocc ε hε
  exact ⟨N₀, fun N hN hN2 β hβ hβB q hqm hq1 hqb =>
    hN₀ N hN (hLevel s N) (hW N hN2).1 (hW N hN2).2 β hβ hβB q hqm hqb hq1⟩

/-- `eq:bad`, unconditionally (from the proved `periodic_bulk`). -/
theorem eqBad : EqBadStmt :=
  eqBad_of_bulk (periodicBulkCentered_of_stmt PeriodicBulk.Assembly6.periodic_bulk)

/-- The smooth case of `thm:scoreextension`, conditional on the three remaining leaves. -/
theorem scoreExtensionSmooth_of_three (hmac : MacroLevelsStmt) (hmid : MiddleStmt)
    (hmic : MicrosumStmt) : Mollify.ScoreExtensionSmooth :=
  scoreExtensionSmooth_of_parts eqBad hmac (shrinkingLevels_of_parts hmid hmic)

end RieszPoincare.Providers.SmoothCase
