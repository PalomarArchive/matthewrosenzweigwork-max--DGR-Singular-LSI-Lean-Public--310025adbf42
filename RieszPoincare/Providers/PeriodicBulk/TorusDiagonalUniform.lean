module

/-
`eq:periodic-bulk-diagonal` on the torus with the source's parameter choice (App. A,
L4421–L4477): `a = β/N`, `0 ≤ β ≤ B`, occupation limits `k_j = max{M, ⌈K N 2^{-ju}⌉}`,
`u < d`, and `K`, then `N`, above explicit thresholds (`torus_thresholds`,
`torus_K_eventually`, `torus_N_eventually`). The premises `hz₀`, `hsmall` of `torus_diagonal`
are discharged; the normalizer is `z₀ = z_*/2` with `z_* = e^{-BΓ}`, `Γ = Q ∫ G dm`
(the source's `z_* = e^{-B q₊ ‖G‖₁}`, L4364–L4367, and `z₀ = z_*/2`, L4438).

Also the well-formedness facts of the torus Gibbs data (`torus_wf`), so that the operators
`Lop`, `Tgen` can be formed without further assumptions.
-/
public import RieszPoincare.Providers.PeriodicBulk.Thresholds

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.PeriodicBulk

open MeasureTheory Set Finset
open scoped InnerProductSpace

attribute [local instance] torusAdmDec

/-- `Γ = Q ∫ G dm`, the bound on `∫ G(·, y) dσ` for `σ = q·m`, `q ≤ Q`. -/
noncomputable def torusΓ (d : ℕ) (s κ c₀ Q : ℝ) : ℝ :=
  Q * ∫ x, (RieszKernel d s κ 0 x + c₀) ∂(volume : Measure (UnitAddTorus (Fin d)))

lemma torusΓ_nonneg (d : ℕ) (s κ c₀ : ℝ) (hc₀ : ∀ x, 0 ≤ RieszKernel d s κ 0 x + c₀) (Q : ℝ)
    (hQ : 0 ≤ Q) : 0 ≤ torusΓ d s κ c₀ Q :=
  mul_nonneg hQ (integral_nonneg hc₀)

variable (d : ℕ) (hd : 2 ≤ d) (s κ : ℝ) (hs : (d : ℝ) - 2 < s) (hsd : s < d) (hκ : 0 < κ)
  (c₀ : ℝ) (hc₀ : ∀ x, 0 ≤ RieszKernel d s κ 0 x + c₀)
  (q : UnitAddTorus (Fin d) → ℝ) (hqm : Measurable q) (hq0 : ∀ x, 0 ≤ q x) (Q : ℝ)
  (hqQ : ∀ x, q x ≤ Q)
  [IsProbabilityMeasure ((volume : Measure (UnitAddTorus (Fin d))).withDensity
    fun x => ENNReal.ofReal (q x))]
  (J : ℕ) (K : ℝ) (M N : ℕ) (hM : 0 < M) (u : ℝ) (c : ℝ) (hc : 0 < c)

include hd hs hsd hκ hc₀ in
/-- Well-formedness of the torus Gibbs data `ρ = c e^{-aE} 1{adm}`, `b = gibbsB` (`a ≥ 0`):
measurability, `ρ ≥ 0`, `b ≤ 1` and detailed balance. -/
lemma torus_wf (a : ℝ) (ha : 0 ≤ a) (hc0 : 0 ≤ c) :
    Measurable (fun X : Fin N → UnitAddTorus (Fin d) =>
      c * gibbsRho (torusG d s κ c₀) a (torusAdm d J K M N u) X) ∧
    Measurable (gibbsB (N := N) (torusG d s κ c₀) a (torusAdm d J K M N u)) ∧
    (∀ X : Fin N → UnitAddTorus (Fin d),
      0 ≤ c * gibbsRho (torusG d s κ c₀) a (torusAdm d J K M N u) X) ∧
    (∀ p : (Fin N → UnitAddTorus (Fin d)) × UnitAddTorus (Fin d),
      gibbsB (torusG d s κ c₀) a (torusAdm d J K M N u) p ≤ 1) ∧
    (∀ i : Fin N, ∀ p,
      (fun X => c * gibbsRho (torusG d s κ c₀) a (torusAdm d J K M N u) X) (exch i p).1 *
        gibbsB (torusG d s κ c₀) a (torusAdm d J K M N u) (exch i p) =
      (fun X => c * gibbsRho (torusG d s κ c₀) a (torusAdm d J K M N u) X) p.1 *
        gibbsB (torusG d s κ c₀) a (torusAdm d J K M N u) p) := by
  have hadm := measurableSet_occAdm (torusIdx d) (measurable_torusIdx d) J (torusCap K M N u)
  have hGm := measurable_torusG d hd s κ hs hsd hκ c₀
  refine ⟨measurable_gibbsRho _ a (torusAdm d J K M N u) hGm hadm c,
    measurable_gibbsB _ a (torusAdm d J K M N u) hGm hadm,
    fun X => gibbsRho_nonneg _ a (torusAdm d J K M N u) c hc0 X,
    fun p => gibbsB_le_one _ a (torusAdm d J K M N u) ha (fun x y => hc₀ _) p,
    fun i p => gibbs_hbal _ a (torusAdm d J K M N u) (torusG_symm d hd s κ hs hsd hκ c₀)
      (occAdm_perm (torusIdx d) J (torusCap K M N u))
      (occAdm_mono (torusIdx d) J (torusCap K M N u)) c i p⟩

include hd hs hsd hκ hc₀ hqm hq0 hqQ hM hc in
/-- **`eq:periodic-bulk-diagonal` on the torus, uniform form** (L4475–L4477): for `u < d`,
`0 ≤ β ≤ B`, `a = β/N`, and `K`, `N` above the explicit thresholds,
`∑_i ‖L_i f‖² ≥ (z₀/2) J(f)` with `z₀ = e^{-BΓ}/2`. -/
theorem torus_diagonal_uniform (B β : ℝ) (hβ0 : 0 ≤ β) (hβB : β ≤ B) (hN : 0 < N) (hK : 0 < K)
    (hu : 0 < u) (hud : u < d)
    (hK1 : 4 * (Q / K / (1 - ((2 : ℝ) ^ ((d : ℝ) - u))⁻¹)) ≤
      Real.exp (-(B * torusΓ d s κ c₀ Q)))
    (hK2 : 32 * Q * (2 / K) ^ ((d : ℝ) / u) ≤ Real.exp (-(B * torusΓ d s κ c₀ Q)))
    (hN1 : 16 * B * torusΓ d s κ c₀ Q ≤ N * Real.exp (-(B * torusΓ d s κ c₀ Q)))
    (hρm : Measurable fun X : Fin N → UnitAddTorus (Fin d) =>
      c * gibbsRho (torusG d s κ c₀) (β / N) (torusAdm d J K M N u) X)
    (hbm : Measurable (gibbsB (N := N) (torusG d s κ c₀) (β / N) (torusAdm d J K M N u)))
    (hρ0 : ∀ X : Fin N → UnitAddTorus (Fin d),
      0 ≤ c * gibbsRho (torusG d s κ c₀) (β / N) (torusAdm d J K M N u) X)
    (hb1 : ∀ p : (Fin N → UnitAddTorus (Fin d)) × UnitAddTorus (Fin d),
      gibbsB (torusG d s κ c₀) (β / N) (torusAdm d J K M N u) p ≤ 1)
    (hbal : ∀ i : Fin N, ∀ p,
      (fun X => c * gibbsRho (torusG d s κ c₀) (β / N) (torusAdm d J K M N u) X) (exch i p).1 *
        gibbsB (torusG d s κ c₀) (β / N) (torusAdm d J K M N u) (exch i p) =
      (fun X => c * gibbsRho (torusG d s κ c₀) (β / N) (torusAdm d J K M N u) X) p.1 *
        gibbsB (torusG d s κ c₀) (β / N) (torusAdm d J K M N u) p)
    (f : Lp ℝ 2 (Pstar ((volume : Measure (UnitAddTorus (Fin d))).withDensity
      fun x => ENNReal.ofReal (q x)) fun X : Fin N → UnitAddTorus (Fin d) =>
      c * gibbsRho (torusG d s κ c₀) (β / N) (torusAdm d J K M N u) X)) :
    Real.exp (-(B * torusΓ d s κ c₀ Q)) / 2 / 2 *
      ⟪f, Tgen ((volume : Measure (UnitAddTorus (Fin d))).withDensity
          fun x => ENNReal.ofReal (q x)) (fun X : Fin N → UnitAddTorus (Fin d) =>
          c * gibbsRho (torusG d s κ c₀) (β / N) (torusAdm d J K M N u) X)
        (gibbsB (torusG d s κ c₀) (β / N) (torusAdm d J K M N u)) hρm hbm hρ0 hb1 hbal f⟫_ℝ ≤
      ∑ i, ‖Lop ((volume : Measure (UnitAddTorus (Fin d))).withDensity
          fun x => ENNReal.ofReal (q x)) (fun X : Fin N → UnitAddTorus (Fin d) =>
          c * gibbsRho (torusG d s κ c₀) (β / N) (torusAdm d J K M N u) X)
        (gibbsB (torusG d s κ c₀) (β / N) (torusAdm d J K M N u)) hρm hbm hρ0 hb1 hbal i f‖ ^ 2 := by
  have hQ : 0 ≤ Q := (hq0 0).trans (hqQ 0)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have ha : 0 ≤ β / N := div_nonneg hβ0 hNr.le
  have hΓ := torusΓ_nonneg d s κ c₀ hc₀ Q hQ
  obtain ⟨h1, h2⟩ := torus_thresholds d (by omega) K hK M N hN u hu hud Q hQ J
    (torusΓ d s κ c₀ Q) B β hΓ hβB hK1 hK2 hN1
  have he := Real.exp_pos (-(B * torusΓ d s κ c₀ Q))
  unfold torusΓ at h1 h2 he
  have key := torus_diagonal d hd s κ hs hsd hκ c₀ hc₀ q hqm hq0 Q hqQ J K M N hM u (β / N) ha
    c hc hρm hbm hρ0 hb1 hbal (by linarith) (by linarith) f
  have hJ := inner_Tgen_nonneg _ _ _ hρm hbm hρ0 hb1 hbal
    (gibbsB_nonneg (torusG d s κ c₀) (β / N) (torusAdm d J K M N u)) f
  refine le_trans ?_ key
  refine mul_le_mul_of_nonneg_right ?_ hJ
  unfold torusΓ
  linarith

end RieszPoincare.Providers.PeriodicBulk
