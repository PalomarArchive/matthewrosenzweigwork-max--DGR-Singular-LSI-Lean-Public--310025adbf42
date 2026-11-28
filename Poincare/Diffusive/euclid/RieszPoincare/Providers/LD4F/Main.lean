import RieszPoincare.Providers.LD4F.FiniteN

set_option autoImplicit false

/-!
# LD4-F: `LD4.LD4FiniteNStep` (E-65; source L3900–L3917)

`ld4FiniteNStep : LD4FiniteNStep`.  Along the sequence, `integral_cylW_ldIntegrand_le` at
`N = N_k` gives the bound with

`ε_k = N_k⁻¹(‖Φ‖∞|div v(0)| + C_G) + √(N_k⁻¹)·‖Φ‖∞‖v‖∞(1 + ℰ_k)`,

which tends to `0` because `N_k → ∞` (`StrictMono`) and `ℰ_k → 0`.  `L ≥ 0`, the Lipschitz
bound, `∫e^b = 1` and the smoothness of `b_k` come from `SmoothBPClass`/`BPClass`.
-/

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.Providers.LD4F

open RieszPoincare.Providers.BoundedProfile RieszPoincare.Providers.BPFixed
open RieszPoincare.Providers.LD4

/-- **LD4-F** (source L3900–L3917), proved. -/
theorem ld4FiniteNStep : LD4FiniteNStep := by
  intro d s bds hP B L C₁ κ α N βs bs g hseq v hv hvc σ hσ n φ Φ hΦ
  obtain ⟨hd2, hs1, -, hbds⟩ := hP
  have hd : 0 < d := by omega
  have hd2' : (2 : ℝ) ≤ d := by exact_mod_cast hd2
  have hs : 0 < s := by linarith
  obtain ⟨hNmono, hN2, hβ, hbc, hg, -, hg1, hE⟩ := hseq
  have hL : 0 ≤ L := (hbc 0).2.1.1
  obtain ⟨V, hV⟩ := hv.continuous.bounded_above_of_compact_support hvc
  obtain ⟨hφ, hΦs, ⟨M, hM⟩, hΦ0⟩ := hΦ
  have hφ1 : ∀ l, CcNonneg (φ l) ∧ ContDiff ℝ 1 (φ l) :=
    fun l => ⟨(hφ l).1, (hφ l).2.of_le (by exact_mod_cast le_top)⟩
  have hΦ1 : ContDiff ℝ 1 Φ := hΦs.of_le (by exact_mod_cast le_top)
  obtain ⟨CG, hCG⟩ := exists_bound_inner_gradient_cylG hφ1 hΦ1 hV
  set A : ℝ := M * |spatialDiv v 0| + CG
  set ℰ : ℕ → ℝ := fun k => PhysicalEnergy (bpLaw d (N k) s bds (βs k) (bs k)) (g k)
  refine ⟨fun k => ((N k : ℝ))⁻¹ * A + Real.sqrt ((N k : ℝ)⁻¹) * (M * V * (1 + ℰ k)), ?_,
    fun k => ?_⟩
  · have hNt : Tendsto (fun k => ((N k : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hNmono.tendsto_atTop)
    have hNs : Tendsto (fun k => Real.sqrt ((N k : ℝ))⁻¹) atTop (𝓝 0) := by
      have h := (Real.continuous_sqrt.tendsto 0).comp hNt
      rw [Real.sqrt_zero] at h
      exact h
    have hB : Tendsto (fun k => M * V * (1 + ℰ k)) atTop (𝓝 (M * V * (1 + 0))) :=
      (tendsto_const_nhds.add hE).const_mul _
    simpa using (hNt.mul_const A).add (hNs.mul hB)
  · have hN : 0 < N k := by have := hN2 k; omega
    have hNr : (0 : ℝ) < N k := by exact_mod_cast hN
    obtain ⟨hb, ⟨-, hlip, hb1, -⟩, -⟩ := hbc k
    have key := integral_cylW_ldIntegrand_le hN hd hs hbds (hβ k).1 hL hσ
      (hb.of_le (by exact_mod_cast le_top)) hlip hb1 (hv.of_le (by exact_mod_cast le_top)) hV
      ((hg k).1.of_le (by exact_mod_cast le_top)) (hg k).2 (hg1 k)
      (φ := φ) (fun l => ⟨(hφ1 l).2, (hφ l).1.2.2⟩) hΦ1
      (fun y => (le_abs_self _).trans (hM y)) hΦ0 (hCG (N k) hN)
    refine key.trans (le_of_eq ?_)
    have hsq : Real.sqrt ((N k : ℝ))⁻¹ = ((N k : ℝ))⁻¹ * Real.sqrt (N k) := by
      rw [Real.sqrt_inv]
      have h0 : Real.sqrt (N k : ℝ) ≠ 0 := (Real.sqrt_pos.2 hNr).ne'
      field_simp
      rw [Real.sq_sqrt hNr.le]
    show _ = ((N k : ℝ))⁻¹ * A + Real.sqrt ((N k : ℝ)⁻¹) * (M * V * (1 + ℰ k))
    rw [hsq]
    ring

end RieszPoincare.Providers.LD4F
