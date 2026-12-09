module

public import Mathlib
public import UniformLSI.Lib.Forms.Hess
public import UniformLSI.Lib.MobCurv.MobE4
public import UniformLSI.Lib.MobCurv.ShortId
public import UniformLSI.Lib.Sparse.Kern
public import UniformLSI.Lib.Replace.Basic

/-!
# The fibre inequality for a selected label set

For a fixed exterior configuration the unnormalized conditional density of the selected labels is
`q_S e^{-V}` with `V = H + U_ext`.  The weighted matrix of `mobile_coulomb_curvature`, the exact
integration by parts `Mobile.ibp_square_completion` and the Laplacian bound of the Coulomb core give
`∫ H v² ρ ≤ A ∫ |∇ v|² ρ + K β m ∫ v² ρ`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal Matrix

namespace UniformLSI.Lib.Forms

open UniformLSI UniformLSI.Lib.Mobile UniformLSI.Lib.Sparse UniformLSI.Lib.PosSplit
  UniformLSI.Lib.ReplGap UniformLSI.Lib.GroundState UniformLSI.Lib.MobCurv

noncomputable section

variable {d m N : ℕ}

theorem Ue_contract_le {g : Torus d → ℝ} (hG : IsSmoothTest fun Y : Config d 1 => g (Y 0))
    {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ t : Torus d, ∑ p, hessT g t p p ≤ K) {lam : ℝ} (hlam : 0 ≤ lam)
    (τ : Fin m → Fin N) (X : Config d N) (u : Config d m)
    {B : Matrix (Fin m × Fin d) (Fin m × Fin d) ℝ} {M qlo : ℝ} {qa : Fin m → ℝ} (hM : 0 ≤ M)
    (hqlo : 0 < qlo) (hqa : ∀ a, qlo ≤ qa a)
    (hdiag : ∀ (i : Fin m) (p p' : Fin d), B (i, p) (i, p') = if p = p' then M / qa i else 0) :
    ∑ c, ∑ c', B c c' * hessEntry (fun u : Config d m => lam * mixedE g τ X u) u c c' ≤
      m * (M / qlo * (lam * N * K)) := by
  classical
  rw [contract_mixedE hG lam τ X u hdiag]
  have hcard : ((extSet τ).card : ℝ) ≤ N := by
    have : (extSet τ).card ≤ N := by
      calc (extSet τ).card ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_univ _
        _ = N := by simp
    exact_mod_cast this
  calc ∑ a, M / qa a * lam * ∑ j ∈ extSet τ, ∑ p, hessT g (u a - X j) p p
      ≤ ∑ _a : Fin m, M / qlo * (lam * N * K) := by
        refine Finset.sum_le_sum fun a _ => ?_
        have hqa0 : 0 < qa a := hqlo.trans_le (hqa a)
        have hS : ∑ j ∈ extSet τ, ∑ p, hessT g (u a - X j) p p ≤ N * K := by
          calc ∑ j ∈ extSet τ, ∑ p, hessT g (u a - X j) p p ≤ ∑ _j ∈ extSet τ, K :=
                Finset.sum_le_sum fun j _ => hK _
            _ = (extSet τ).card * K := by simp
            _ ≤ N * K := mul_le_mul_of_nonneg_right hcard hK0
        have h1 : M / qa a ≤ M / qlo := div_le_div_of_nonneg_left hM hqlo (hqa a)
        calc M / qa a * lam * ∑ j ∈ extSet τ, ∑ p, hessT g (u a - X j) p p
            ≤ M / qa a * lam * (N * K) :=
              mul_le_mul_of_nonneg_left hS (mul_nonneg (div_nonneg hM hqa0.le) hlam)
          _ = (M / qa a) * (lam * N * K) := by ring
          _ ≤ M / qlo * (lam * N * K) :=
              mul_le_mul_of_nonneg_right h1 (mul_nonneg (mul_nonneg hlam (Nat.cast_nonneg _)) hK0)
    _ = m * (M / qlo * (lam * N * K)) := by simp

theorem norm_labeledGradient_sq_sum {v : Config d m → ℝ} (hv : IsSmoothTest v) (u : Config d m) :
    ‖labeledGradient v hv u‖ ^ 2 = ∑ l, ∑ c, gradEntry v u (l, c) ^ 2 := by
  rw [norm_labeledGradient_sq hv, dotProduct, Fintype.sum_prod_type]
  simp only [sq]

theorem bm_smooth {F : Config d m → ℝ} (hF : IsSmoothTest F) : BM F :=
  ⟨measurable_of_isSmoothTest hF, exists_bound_of_isSmoothTest hF⟩

theorem bm_exp_neg {V : Config d m → ℝ} (hV : IsSmoothTest V) : BM fun u => Real.exp (-V u) := by
  obtain ⟨Cv, hCv⟩ := exists_bound_of_isSmoothTest hV
  refine ⟨(measurable_of_isSmoothTest hV).neg.exp, Real.exp Cv, fun u => ?_⟩
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.2 (by linarith [neg_abs_le (V u), hCv u])

/-- The fibre inequality: the energy of the selected labels against `v² q e^{-V}`. -/
theorem fibre_ineq (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) (p : ℕ) (hp : 1 < p) {R : ℝ}
    (hR : 0 < R) (qlo qhi : ℝ) (hqlo : 0 < qlo) (hqq : qlo ≤ qhi) :
    ∃ A K : ℝ, 0 ≤ A ∧ 0 ≤ K ∧ ∀ (N m : ℕ) (τ : Fin m → Fin N) (ε : ℝ≥0), 0 < ε →
      ∀ q : Fin m → Torus d → ℝ, MeasRef m qlo qhi q → ∀ lam : ℝ, 0 ≤ lam →
      ∀ X : Config d N, ∀ v : Config d m → ℝ, IsSmoothTest v →
        ∫ u, (lam * pairEnergy (shortKernel d ((d : ℝ) - 2) a p R ε) u) * v u ^ 2 *
            ((∏ l, q l (u l)) * Real.exp (-(lam * pairEnergy (shortKernel d ((d : ℝ) - 2) a p R ε) u +
              lam * mixedE (shortKernel d ((d : ℝ) - 2) a p R ε) τ X u))) ∂configHaar d m ≤
          A * ∫ u, (∑ l, ∑ c, gradEntry v u (l, c) ^ 2) *
              ((∏ l, q l (u l)) * Real.exp (-(lam * pairEnergy (shortKernel d ((d : ℝ) - 2) a p R ε) u +
                lam * mixedE (shortKernel d ((d : ℝ) - 2) a p R ε) τ X u))) ∂configHaar d m +
            K * (lam * N * m + lam * m ^ 2) * ∫ u, v u ^ 2 *
              ((∏ l, q l (u l)) * Real.exp (-(lam * pairEnergy (shortKernel d ((d : ℝ) - 2) a p R ε) u +
                lam * mixedE (shortKernel d ((d : ℝ) - 2) a p R ε) τ X u))) ∂configHaar d m := by
  classical
  obtain ⟨hWs, hWe, hWG, hcore⟩ := shortKernel_eq_coreG d hd a ha p hp hR
  obtain ⟨C, c, M, hc, hC0, hM0, hE4⟩ := mobile_coulomb_curvature d hd a ha (1 / 2)
    (by norm_num) (by norm_num) hWs hWe hWG qlo qhi hqlo hqq
  obtain ⟨K0, hK00, hK0⟩ := short_lapE_le d hd ha hp hR
  have hcne : c ≠ 0 := hc.ne'
  have hS1 : 0 ≤ C / c * (M / qlo * K0) :=
    mul_nonneg (div_nonneg hC0 hc.le) (mul_nonneg (div_nonneg hM0 hqlo.le) hK00)
  have hS2 : 0 ≤ (C ^ 2 + c * C) / c :=
    div_nonneg (add_nonneg (sq_nonneg C) (mul_nonneg hc.le hC0)) hc.le
  refine ⟨C / c * C, C / c * (M / qlo * K0) + (C ^ 2 + c * C) / c,
    mul_nonneg (div_nonneg hC0 hc.le) hC0, add_nonneg hS1 hS2, ?_⟩
  intro N m τ ε hε q hq lam hlam X v hv
  set g := shortKernel d ((d : ℝ) - 2) a p R ε with hgdef
  obtain ⟨B, hBm, hBs, hBp, hBd, hBdiv, hBhess⟩ := hE4 m ε hε q hq
  have hqm : ∀ l, Measurable (q l) := hq.1
  have hq0 : ∀ l z, 0 ≤ q l z := fun l z => hqlo.le.trans (hq.2 l z).1
  have hqle : ∀ l z, q l z ≤ qhi := fun l z => (hq.2 l z).2
  have hG : IsSmoothTest fun Y : Config d 1 => g (Y 0) := Replace.isSmoothTest_short d hd a hp hR hε
  have hH : IsSmoothTest fun u : Config d m => lam * pairEnergy g u :=
    isSmoothTest_const_mul' (isSmoothTest_pairEnergy hG) lam
  have hU : IsSmoothTest fun u : Config d m => lam * mixedE g τ X u :=
    isSmoothTest_const_mul' (isSmoothTest_mixedE hG τ X) lam
  have hV : IsSmoothTest fun u : Config d m => lam * pairEnergy g u + lam * mixedE g τ X u :=
    hH.add hU
  have hgc : coreG d hd a ha (shortW d a p R) ε = g := (funext (hcore ε hε)).symm
  have hmcE : mcEnergy d hd a ha (shortW d a p R) ε m lam = fun u => lam * pairEnergy g u := by
    funext u
    simp only [mcEnergy, hgc]
  have hK : ∀ t : Torus d, ∑ p, hessT g t p p ≤ K0 := fun t => hK0 ε hε (torusRep d t)
  -- pointwise energy bound
  have hpt : ∀ u : Config d m, lam * pairEnergy g u ≤
      C / c * (-(∑ k, ∑ k', B u k k' * hessEntry
        (fun u : Config d m => lam * pairEnergy g u + lam * mixedE g τ X u) u k k')) +
        (C / c * (M / qlo * K0) * (lam * N * m) + (C ^ 2 + c * C) / c * (lam * m ^ 2)) := by
    intro u
    obtain ⟨h1, h2, -⟩ := hBhess lam hlam u
    rw [hmcE] at h1
    rw [hmcE] at h2
    have hUe := Ue_contract_le hG hK00 hK hlam τ X u hM0 hqlo (qa := fun l => q l (u l))
      (fun l => (hq.2 l (u l)).1) (hBd u)
    have hsplit : ∑ k, ∑ k', B u k k' * hessEntry
        (fun u : Config d m => lam * pairEnergy g u + lam * mixedE g τ X u) u k k' =
        ∑ k, ∑ k', B u k k' * hessEntry (fun u : Config d m => lam * pairEnergy g u) u k k' +
        ∑ k, ∑ k', B u k k' * hessEntry (fun u : Config d m => lam * mixedE g τ X u) u k k' := by
      simp only [hessEntry_add hH hU, mul_add, Finset.sum_add_distrib]
    rw [hsplit]
    have h3 := mul_le_mul_of_nonneg_left h1 hC0
    have h4 := mul_le_mul_of_nonneg_left h2 hc.le
    have h5 := mul_le_mul_of_nonneg_left hUe hC0
    beta_reduce at h2 h4
    refine le_of_mul_le_mul_left ?_ hc
    have key : ∀ T : ℝ, c * (C / c * (-T) + (C / c * (M / qlo * K0) * (lam * N * m) +
        (C ^ 2 + c * C) / c * (lam * m ^ 2))) =
        C * (-T) + C * (M / qlo * K0) * (lam * N * m) + (C ^ 2 + c * C) * (lam * m ^ 2) := by
      intro T
      field_simp
      ring
    rw [key]
    nlinarith [h3, h4, h5]
  have hBMB : ∀ k k', BM fun u : Config d m => B u k k' := fun k k' =>
    ⟨hBm k k', |C|, fun u =>
      abs_entry_le (hBs u) (fun ξ => (hBp u ξ).1) (fun ξ => (hBp u ξ).2) k k'⟩
  have hBMQ : BM fun u : Config d m => ∏ l, q l (u l) := bm_prodq hqm hq0 hqle
  have hBMrho : BM fun u : Config d m => (∏ l, q l (u l)) *
      Real.exp (-(lam * pairEnergy g u + lam * mixedE g τ X u)) := hBMQ.mul (bm_exp_neg hV)
  have hBMv2 : BM fun u : Config d m => v u ^ 2 := (bm_smooth hv).pow 2
  have hBMT : BM fun u : Config d m => ∑ k, ∑ k', B u k k' * hessEntry
      (fun u : Config d m => lam * pairEnergy g u + lam * mixedE g τ X u) u k k' :=
    BM.sum _ fun k _ => BM.sum _ fun k' _ =>
      (hBMB k k').mul (bm_smooth (isSmoothTest_hessEntry hV k k'))
  have hI1 := ((hBMv2.mul hBMT).neg.mul hBMrho).integrable (μ := configHaar d m)
  have hI2 := (hBMv2.mul hBMrho).integrable (μ := configHaar d m)
  have hI3 := (((bm_smooth hH).mul hBMv2).mul hBMrho).integrable (μ := configHaar d m)
  have hibp := ibp_square_completion (B := B) (q := fun u : Config d m => ∏ l, q l (u l))
    (C := C) (qp := qhi ^ m) hBm (measurable_prodq hqm) (fun u => prodq_nonneg hq0 u)
    (fun u => prodq_le hq0 hqle u) (Filter.Eventually.of_forall hBs)
    (Filter.Eventually.of_forall fun u ξ => (hBp u ξ).1)
    (Filter.Eventually.of_forall fun u ξ => (hBp u ξ).2) hBdiv hV hv
  have hibp' := hibp.1.trans hibp.2
  simp only [norm_labeledGradient_sq_sum] at hibp'
  have hnn : 0 ≤ ∫ u, v u ^ 2 * ((∏ l, q l (u l)) *
      Real.exp (-(lam * pairEnergy g u + lam * mixedE g τ X u))) ∂configHaar d m :=
    integral_nonneg fun u => mul_nonneg (sq_nonneg _)
      (mul_nonneg (prodq_nonneg hq0 u) (Real.exp_pos _).le)
  have hlN : 0 ≤ lam * N * m := by positivity
  have hlm : 0 ≤ lam * m ^ 2 := by positivity
  calc _ ≤ ∫ u, (C / c * ((-(v u ^ 2 * ∑ k, ∑ k', B u k k' * hessEntry
          (fun u : Config d m => lam * pairEnergy g u + lam * mixedE g τ X u) u k k')) *
          ((∏ l, q l (u l)) * Real.exp (-(lam * pairEnergy g u + lam * mixedE g τ X u)))) +
        (C / c * (M / qlo * K0) * (lam * N * m) + (C ^ 2 + c * C) / c * (lam * m ^ 2)) *
          (v u ^ 2 * ((∏ l, q l (u l)) *
            Real.exp (-(lam * pairEnergy g u + lam * mixedE g τ X u))))) ∂configHaar d m := by
        refine integral_mono hI3 ((hI1.const_mul _).add (hI2.const_mul _)) fun u => ?_
        have h0 : 0 ≤ v u ^ 2 * ((∏ l, q l (u l)) *
            Real.exp (-(lam * pairEnergy g u + lam * mixedE g τ X u))) :=
          mul_nonneg (sq_nonneg _) (mul_nonneg (prodq_nonneg hq0 u) (Real.exp_pos _).le)
        have := mul_le_mul_of_nonneg_right (hpt u) h0
        simp only at this ⊢
        nlinarith [this]
    _ = C / c * ∫ u, (-(v u ^ 2 * ∑ k, ∑ k', B u k k' * hessEntry
          (fun u : Config d m => lam * pairEnergy g u + lam * mixedE g τ X u) u k k')) *
          ((∏ l, q l (u l)) * Real.exp (-(lam * pairEnergy g u + lam * mixedE g τ X u)))
          ∂configHaar d m +
        (C / c * (M / qlo * K0) * (lam * N * m) + (C ^ 2 + c * C) / c * (lam * m ^ 2)) *
          ∫ u, v u ^ 2 * ((∏ l, q l (u l)) *
            Real.exp (-(lam * pairEnergy g u + lam * mixedE g τ X u))) ∂configHaar d m := by
        rw [integral_add (hI1.const_mul _) (hI2.const_mul _), integral_const_mul,
          integral_const_mul]
    _ ≤ C / c * (C * ∫ u, (∑ l, ∑ c, gradEntry v u (l, c) ^ 2) *
          ((∏ l, q l (u l)) * Real.exp (-(lam * pairEnergy g u + lam * mixedE g τ X u)))
          ∂configHaar d m) +
        (C / c * (M / qlo * K0) * (lam * N * m) + (C ^ 2 + c * C) / c * (lam * m ^ 2)) *
          ∫ u, v u ^ 2 * ((∏ l, q l (u l)) *
            Real.exp (-(lam * pairEnergy g u + lam * mixedE g τ X u))) ∂configHaar d m := by
        gcongr
    _ ≤ _ := by
        have : (C / c * (M / qlo * K0) * (lam * N * m) + (C ^ 2 + c * C) / c * (lam * m ^ 2)) ≤
            (C / c * (M / qlo * K0) + (C ^ 2 + c * C) / c) * (lam * N * m + lam * m ^ 2) := by
          nlinarith [mul_nonneg hS1 hlm, mul_nonneg hS2 hlN]
        nlinarith [mul_le_mul_of_nonneg_right this hnn]

end

end UniformLSI.Lib.Forms
